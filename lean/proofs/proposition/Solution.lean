import Target

/-!
Proof of Manabe's Conjecture 1 for the restricted amalgamation nim.

The Grundy number has the closed form `grundy x y z = 2 H + L`, where
`H = ⌊x/2⌋ ⊕ ⌊y/2⌋ ⊕ ⌊z/2⌋` and `L ∈ {0, 1}` is the parity of `x + y + z` corrected by one
arithmetic predicate on the halves. This is proved by strong induction on the size: the
value `2 H + L` is never attained by an option (ordinary moves change the formula, mergers
are excluded by a low-bit argument), and every smaller value is attained by some option.
Since `(x ⊕ y ⊕ z) / 2 = H`, the Grundy number and `x ⊕ y ⊕ z` have the same half, which is
the statement of both parts of the conjecture.

The argument is adapted from the TrureTuring declaration
`D5/S0/Certificates/Games/ManabeRestrictedAmalgamationNim` at commit
2882afff00aba75d4fbf75339d3ca237942c4588 (Apache-2.0), restated against the target
definitions `ManabeRestrictedAmalgamationNim.*`; the TrureTuring `mex` from
`D5/S0/Certificates/Games/AbukuEnforceNimberDomination` is replaced by the target's `mex`,
which is the same infimum of the missing values.
-/

open ManabeRestrictedAmalgamationNim (mex move size grundy)

private theorem mn_add_xor_and (a b : ℕ) : a + b = (a ^^^ b) + 2 * (a &&& b) := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · simp [ha]
    have hi := ih (a / 2) (by omega) (b / 2)
    have ax : a = Nat.bit (a % 2 = 1) (a / 2) := by
      simpa only [Nat.shiftRight_one] using (Nat.bit_decide_mod_two_eq_one_shiftRight_one a).symm
    have bx : b = Nat.bit (b % 2 = 1) (b / 2) := by
      simpa only [Nat.shiftRight_one] using (Nat.bit_decide_mod_two_eq_one_shiftRight_one b).symm
    conv_lhs => rw [ax, bx]
    conv_rhs => rw [ax, bx, Nat.xor_bit, Nat.land_bit]
    cases ha' : decide (a % 2 = 1) <;> cases hb' : decide (b % 2 = 1) <;>
      simp only [ha', hb', Bool.bne_false, Bool.false_bne, Bool.bne_true,
        Bool.true_bne, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.not_false, Bool.not_true, Nat.bit_false, Nat.bit_true] <;> omega

private theorem mn_disjoint_add (a b c : ℕ) (h : a &&& b = 0) :
    (a + b) &&& c = 0 ↔ a &&& c = 0 ∧ b &&& c = 0 := by
  have ha : a < 2 ^ (a + b) := lt_of_le_of_lt (Nat.le_add_right a b) Nat.lt_two_pow_self
  have hb : b < 2 ^ (a + b) := lt_of_le_of_lt (Nat.le_add_left b a) Nat.lt_two_pow_self
  let x := BitVec.ofNat (a + b) a
  let y := BitVec.ofNat (a + b) b
  have hxy : x &&& y = 0 := by
    simp [x, y, ← BitVec.ofNat_and, h]
  have heq := congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero x y hxy)
  rw [BitVec.toNat_add_of_and_eq_zero hxy, BitVec.toNat_or] at heq
  have hs : a + b = a ||| b := by
    simpa [x, y, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using heq
  rw [hs, Nat.and_or_distrib_right]
  constructor
  · intro he
    have h1 := Nat.left_le_or (n := a &&& c) (m := b &&& c)
    have h2 := Nat.right_le_or (n := a &&& c) (m := b &&& c)
    rw [he] at h1 h2
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1,h2⟩
    simp [h1,h2]

private theorem mn_bouton (a b c r : ℕ) (hr : r < a ^^^ b ^^^ c) :
    (∃ u < a, u ^^^ b ^^^ c = r) ∨
    (∃ v < b, a ^^^ v ^^^ c = r) ∨
    (∃ w < c, a ^^^ b ^^^ w = r) := by
  rcases Nat.lt_xor_cases hr with hab | hc
  · rcases Nat.lt_xor_cases hab with ha | hb
    · left
      refine ⟨r ^^^ c ^^^ b, ha, ?_⟩
      simp [Nat.xor_assoc]
    · right; left
      refine ⟨r ^^^ c ^^^ a, hb, ?_⟩
      rw [Nat.xor_comm (r ^^^ c) a, Nat.xor_xor_cancel_left, Nat.xor_xor_cancel_right]
  · right; right
    refine ⟨r ^^^ (a ^^^ b), hc, ?_⟩
    simp [Nat.xor_comm, Nat.xor_left_comm]

private theorem mn_move_decreases {x y z : ℕ} {q : ℕ × ℕ × ℕ} (hq : q ∈ move x y z) :
    size q.1 q.2.1 q.2.2 < size x y z := by
  rcases hq with ⟨u,hu,rfl⟩ | ⟨v,hv,rfl⟩ | ⟨w,hw,rfl⟩ |
    ⟨hx,hy,rfl | rfl⟩ | ⟨hy,hz,rfl | rfl⟩ | ⟨hx,hz,rfl | rfl⟩ <;>
    simp only [size] <;> split_ifs <;> omega

private theorem mn_grundy_eq (x y z : ℕ) :
    grundy x y z = mex {g | ∃ q ∈ move x y z, g = grundy q.1 q.2.1 q.2.2} := by
  rw [grundy]
  congr 1
  ext g
  constructor <;> rintro ⟨q,hq,hg⟩ <;>
    exact ⟨q,hq,by simpa only [ite_eq_left (mn_move_decreases hq)] using hg⟩

private def mn_B (a b c : ℕ) : Prop :=
    (0 < a ∧ 0 < b ∧ a &&& b = 0) ∨
    (0 < a ∧ 0 < c ∧ a &&& c = 0) ∨
    (0 < b ∧ 0 < c ∧ b &&& c = 0)
private def mn_E (a b c : ℕ) : Prop :=
    0 < a ∧ 0 < b ∧ 0 < c ∧ a &&& b = 0 ∧ a &&& c = 0 ∧ b &&& c = 0
private def mn_C (a b c : ℕ) : Prop := mn_B a b c ∧ ¬ mn_E a b c
private instance mn_decidableC (a b c : ℕ) : Decidable (mn_C a b c) := by unfold mn_C mn_B mn_E; infer_instance
private def mn_H (x y z : ℕ) : ℕ := x/2 ^^^ y/2 ^^^ z/2
private def mn_L (x y z : ℕ) : ℕ := (x+y+z+(if mn_C (x/2) (y/2) (z/2) then 1 else 0))%2
private def mn_F (x y z : ℕ) : ℕ := 2 * mn_H x y z + mn_L x y z

private theorem mn_C_swap (a b c : ℕ) : mn_C a b c ↔ mn_C b a c := by
  simp only [mn_C, mn_B, mn_E, Nat.and_comm b a]
  tauto
private theorem mn_C_cycle (a b c : ℕ) : mn_C a b c ↔ mn_C b c a := by
  simp only [mn_C, mn_B, mn_E, Nat.and_comm b a, Nat.and_comm c a]
  tauto
private theorem mn_F_swap (x y z : ℕ) : mn_F x y z = mn_F y x z := by
  simp only [mn_F,mn_H,mn_L, mn_C_swap (x/2) (y/2) (z/2), Nat.xor_comm (x/2) (y/2), Nat.add_comm x y]
private theorem mn_F_cycle (x y z : ℕ) : mn_F x y z = mn_F y z x := by
  simp only [mn_F,mn_H,mn_L, mn_C_cycle (x/2) (y/2) (z/2)]
  congr 2
  · simp [Nat.xor_assoc, Nat.xor_left_comm, Nat.xor_comm]
  · omega

private theorem mn_F_div (x y z : ℕ) : mn_F x y z / 2 = mn_H x y z := by
  simpa only [mn_F, mn_L, Nat.mod_div_self, Nat.add_zero] using
    (Nat.mul_add_div (by decide : 0 < 2) (mn_H x y z) (mn_L x y z))
private theorem mn_F_mod (x y z : ℕ) : mn_F x y z % 2 = mn_L x y z := by
  simpa only [mn_F, mn_L, Nat.mod_mod] using
    (Nat.mul_add_mod_self_left 2 (mn_H x y z) (mn_L x y z))

private theorem mn_merger_correction (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a &&& b = 0) :
    (mn_C a b c ↔ ¬ mn_E a b c) ∧ (mn_C (a+b) 0 c ↔ mn_E a b c) := by
  have hs : 0 < a+b := by exact Nat.add_pos_right a hb
  constructor
  · simp [mn_C,mn_B,ha,hb,hab]
  · simp [mn_C,mn_B,mn_E,ha,hb,hab,hs,mn_disjoint_add a b c hab]

private theorem mn_xor_half (x y z : ℕ) : (x ^^^ y ^^^ z)/2 = mn_H x y z := by
  simp only [Nat.xor_div_two,mn_H]

private theorem mn_ordinary_exclusion (x y z u : ℕ) (hu : u < x) : mn_F u y z ≠ mn_F x y z := by
  intro he
  have hh : mn_H u y z = mn_H x y z := by
    simpa only [mn_F_div] using congrArg (fun n : ℕ => n/2) he
  have hux : u/2 = x/2 := by
    simpa only [mn_H,Nat.xor_left_inj] using hh
  have hm : mn_L u y z = mn_L x y z := by
    simpa only [mn_F_mod] using congrArg (fun n : ℕ => n%2) he
  simp only [mn_L,hux] at hm
  omega

private theorem mn_F_two_choices (b y z r : ℕ) (hh : b ^^^ y/2 ^^^ z/2 = r) :
    (mn_F (2*b) y z = 2*r ∧ mn_F (2*b+1) y z = 2*r+1) ∨
    (mn_F (2*b) y z = 2*r+1 ∧ mn_F (2*b+1) y z = 2*r) := by
  have h0 : mn_H (2*b) y z = r := by simpa [mn_H] using hh
  have h1 : mn_H (2*b+1) y z = r := by
    simp only [mn_H,show (2*b+1)/2=b by simpa using (Nat.mul_add_div (by decide : 0 < 2) b 1)]
    exact hh
  have hc : (2*b)/2 = (2*b+1)/2 := by
    rw [Nat.mul_div_cancel_left b (by decide : 0 < 2), Nat.mul_add_div (by decide : 0 < 2)] <;> rfl
  unfold mn_F mn_L
  rw [h0,h1,hc]
  omega

private theorem mn_lower_blocks (x y z k : ℕ) (hk : k < 2 * mn_H x y z) :
    ∃ q ∈ move x y z, mn_F q.1 q.2.1 q.2.2 = k := by
  have hr : k/2 < mn_H x y z := by exact Nat.div_lt_of_lt_mul hk
  rcases mn_bouton (x/2) (y/2) (z/2) (k/2) hr with
    ⟨u,hu,he⟩ | ⟨v,hv,he⟩ | ⟨w,hw,he⟩
  · have h0 : 2*u < x := by omega
    have h1 : 2*u+1 < x := by omega
    rcases mn_F_two_choices u y z (k/2) he with h | h
    · by_cases hp : k%2=0
      · exact ⟨(2*u,y,z),Or.inl ⟨_,h0,rfl⟩,by dsimp; omega⟩
      · exact ⟨(2*u+1,y,z),Or.inl ⟨_,h1,rfl⟩,by dsimp; omega⟩
    · by_cases hp : k%2=0
      · exact ⟨(2*u+1,y,z),Or.inl ⟨_,h1,rfl⟩,by dsimp; omega⟩
      · exact ⟨(2*u,y,z),Or.inl ⟨_,h0,rfl⟩,by dsimp; omega⟩
  · have he' : v ^^^ z/2 ^^^ x/2 = k/2 := by
      rw [← he]
      simp [Nat.xor_assoc,Nat.xor_comm,Nat.xor_left_comm]
    have h0 : 2*v < y := by omega
    have h1 : 2*v+1 < y := by omega
    have hswap0 : mn_F x (2*v) z = mn_F (2*v) z x := mn_F_cycle _ _ _
    have hswap1 : mn_F x (2*v+1) z = mn_F (2*v+1) z x := mn_F_cycle _ _ _
    rcases mn_F_two_choices v z x (k/2) he' with h | h
    · by_cases hp : k%2=0
      · exact ⟨(x,2*v,z),Or.inr (Or.inl ⟨_,h0,rfl⟩),by dsimp; omega⟩
      · exact ⟨(x,2*v+1,z),Or.inr (Or.inl ⟨_,h1,rfl⟩),by dsimp; omega⟩
    · by_cases hp : k%2=0
      · exact ⟨(x,2*v+1,z),Or.inr (Or.inl ⟨_,h1,rfl⟩),by dsimp; omega⟩
      · exact ⟨(x,2*v,z),Or.inr (Or.inl ⟨_,h0,rfl⟩),by dsimp; omega⟩
  · have he' : w ^^^ x/2 ^^^ y/2 = k/2 := by
      rw [← he]
      simp [Nat.xor_assoc,Nat.xor_comm,Nat.xor_left_comm]
    have h0 : 2*w < z := by omega
    have h1 : 2*w+1 < z := by omega
    have hswap0 : mn_F x y (2*w) = mn_F (2*w) x y := (mn_F_cycle _ _ _).symm
    have hswap1 : mn_F x y (2*w+1) = mn_F (2*w+1) x y := (mn_F_cycle _ _ _).symm
    rcases mn_F_two_choices w x y (k/2) he' with h | h
    · by_cases hp : k%2=0
      · exact ⟨(x,y,2*w),Or.inr (Or.inr (Or.inl ⟨_,h0,rfl⟩)),by dsimp; omega⟩
      · exact ⟨(x,y,2*w+1),Or.inr (Or.inr (Or.inl ⟨_,h1,rfl⟩)),by dsimp; omega⟩
    · by_cases hp : k%2=0
      · exact ⟨(x,y,2*w+1),Or.inr (Or.inr (Or.inl ⟨_,h1,rfl⟩)),by dsimp; omega⟩
      · exact ⟨(x,y,2*w),Or.inr (Or.inr (Or.inl ⟨_,h0,rfl⟩)),by dsimp; omega⟩

private theorem mn_merger_low_bit (x y z : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hh : mn_H (x+y) 0 z = mn_H x y z) :
    mn_L (x+y) 0 z ≠ mn_L x y z := by
  have hs : (x+y)/2 = x/2 ^^^ y/2 := by
    simpa only [mn_H, Nat.zero_div, Nat.xor_zero, Nat.xor_left_inj] using hh
  have ha := mn_add_xor_and (x/2) (y/2)
  have hab : x/2 &&& y/2 = 0 := by omega
  have hs' : (x+y)/2 = x/2+y/2 := by omega
  have hc := mn_merger_correction (x/2) (y/2) (z/2) (by omega) (by omega) hab
  intro he
  simp only [mn_L,Nat.zero_add,Nat.add_zero,Nat.zero_div,hs',hc.1,hc.2] at he
  by_cases hee : mn_E (x/2) (y/2) (z/2) <;> simp_all only [not_true_eq_false,
    not_false_eq_true,ite_true,ite_false] <;> omega

private theorem mn_merger_exclusion (x y z : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) :
    mn_F (x+y) 0 z ≠ mn_F x y z := by
  intro he
  have hh : mn_H (x+y) 0 z = mn_H x y z := by
    simpa only [mn_F_div] using congrArg (fun n : ℕ => n/2) he
  have hm : mn_L (x+y) 0 z = mn_L x y z := by
    simpa only [mn_F_mod] using congrArg (fun n : ℕ => n%2) he
  exact mn_merger_low_bit x y z hx hy hh hm

private theorem mn_exclusion (x y z : ℕ) {q : ℕ × ℕ × ℕ} (hq : q ∈ move x y z) :
    mn_F q.1 q.2.1 q.2.2 ≠ mn_F x y z := by
  rcases hq with ⟨u,hu,rfl⟩ | ⟨v,hv,rfl⟩ | ⟨w,hw,rfl⟩ |
    ⟨hx,hy,rfl | rfl⟩ | ⟨hy,hz,rfl | rfl⟩ | ⟨hx,hz,rfl | rfl⟩
  · exact mn_ordinary_exclusion x y z u hu
  · simpa only [mn_F_swap x v z,mn_F_swap x y z] using mn_ordinary_exclusion y x z v hv
  · rw [← mn_F_cycle w x y, ← mn_F_cycle z x y]
    exact mn_ordinary_exclusion z x y w hw
  · exact mn_merger_exclusion x y z hx hy
  · simpa only [mn_F_swap 0 (x+y) z] using mn_merger_exclusion x y z hx hy
  · simpa only [← mn_F_cycle x y z, ← mn_F_cycle x (y+z) 0] using mn_merger_exclusion y z x hy hz
  · have hf : mn_F x 0 (y+z) = mn_F (y+z) 0 x := by
      rw [mn_F_cycle, mn_F_swap]
    rw [hf,mn_F_cycle x y z]
    exact mn_merger_exclusion y z x hy hz
  · have hf : mn_F (x+z) y 0 = mn_F (x+z) 0 y := by
      rw [mn_F_cycle,mn_F_swap,← mn_F_cycle]
    rw [hf,mn_F_swap x y z, mn_F_cycle y x z]
    exact mn_merger_exclusion x z y hx hz
  · have hf : mn_F 0 y (x+z) = mn_F (x+z) 0 y := (mn_F_cycle _ _ _).symm
    rw [hf,mn_F_swap x y z, mn_F_cycle y x z]
    exact mn_merger_exclusion x z y hx hz

private theorem mn_H_swap (x y z : ℕ) : mn_H x y z = mn_H y x z := by
  simpa only [mn_F_div] using congrArg (fun n : ℕ => n/2) (mn_F_swap x y z)
private theorem mn_H_cycle (x y z : ℕ) : mn_H x y z = mn_H y z x := by
  simpa only [mn_F_div] using congrArg (fun n : ℕ => n/2) (mn_F_cycle x y z)

private theorem mn_odd_target (x y z : ℕ) (hx : x%2=1) (hl : mn_L x y z=1) :
    x-1 < x ∧ mn_F (x-1) y z = 2 * mn_H x y z := by
  have he : (x-1)/2=x/2 := by omega
  constructor
  · omega
  · have hh : mn_H (x-1) y z = mn_H x y z := by simp only [mn_H,he]
    unfold mn_F
    rw [hh]
    simp only [mn_L,he] at hl ⊢
    omega

private theorem mn_even_merge_target (x y z : ℕ) (hx : 2≤x) (hy : 2≤y)
    (hxe : x%2=0) (hye : y%2=0) (hab : x/2 &&& y/2 = 0) (hl : mn_L x y z=1) :
    mn_F (x+y) 0 z = 2 * mn_H x y z := by
  have hs : (x+y)/2=x/2 ^^^ y/2 := by
    have ha := mn_add_xor_and (x/2) (y/2)
    rw [hab] at ha
    omega
  have hh : mn_H (x+y) 0 z = mn_H x y z := by simp [mn_H,hs]
  have hn := mn_merger_low_bit x y z hx hy hh
  have hlt : mn_L (x+y) 0 z < 2 := by exact Nat.mod_lt _ (by decide)
  unfold mn_F
  rw [hh]
  omega

private theorem mn_last_value (x y z : ℕ) (hl : mn_L x y z = 1) :
    ∃ q ∈ move x y z, mn_F q.1 q.2.1 q.2.2 = 2 * mn_H x y z := by
  by_cases hx : x%2=1
  · have ho := mn_odd_target x y z hx hl
    exact ⟨(x-1,y,z), Or.inl ⟨_,ho.1,rfl⟩, ho.2⟩
  by_cases hy : y%2=1
  · have hl' : mn_L y x z = 1 := by
      have he := congrArg (fun n : ℕ => n%2) (mn_F_swap x y z)
      simp only [mn_F_mod] at he
      omega
    have ho := mn_odd_target y x z hy hl'
    refine ⟨(x,y-1,z), Or.inr (Or.inl ⟨_,ho.1,rfl⟩), ?_⟩
    dsimp
    rw [mn_F_swap,mn_H_swap]
    exact ho.2
  by_cases hz : z%2=1
  · have hl' : mn_L z x y = 1 := by
      have he := congrArg (fun n : ℕ => n%2) (mn_F_cycle z x y)
      simp only [mn_F_mod] at he
      omega
    have ho := mn_odd_target z x y hz hl'
    refine ⟨(x,y,z-1), Or.inr (Or.inr (Or.inl ⟨_,ho.1,rfl⟩)), ?_⟩
    dsimp
    rw [← mn_F_cycle (z-1) x y, ← mn_H_cycle z x y]
    exact ho.2
  have hxe : x%2=0 := by exact Nat.mod_two_ne_one.mp hx
  have hye : y%2=0 := by exact Nat.mod_two_ne_one.mp hy
  have hze : z%2=0 := by exact Nat.mod_two_ne_one.mp hz
  have hc : mn_C (x/2) (y/2) (z/2) := by
    by_contra hn
    simp only [mn_L,ite_eq_right hn] at hl
    omega
  rcases hc.1 with ⟨ha,hb,hab⟩ | ⟨ha,hc,hac⟩ | ⟨hb,hc,hbc⟩
  · have ha' : 2≤x := by omega
    have hb' : 2≤y := by omega
    exact ⟨(x+y,0,z), Or.inr (Or.inr (Or.inr (Or.inl ⟨ha',hb',Or.inl rfl⟩))),
      mn_even_merge_target x y z ha' hb' hxe hye hab hl⟩
  · have ha' : 2≤x := by omega
    have hc' : 2≤z := by omega
    have hs : mn_F x z y = mn_F x y z := by rw [mn_F_swap, mn_F_cycle]
    have hls : mn_L x z y = 1 := by
      have hm := congrArg (fun n : ℕ => n%2) hs
      simp only [mn_F_mod] at hm
      omega
    have ho := mn_even_merge_target x z y ha' hc' hxe hze hac hls
    refine ⟨(0,y,x+z), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨ha',hc',Or.inr rfl⟩)))), ?_⟩
    dsimp
    rw [← mn_F_cycle (x+z) 0 y]
    have hh : mn_H x z y=mn_H x y z := by simpa only [mn_F_div] using congrArg (fun n : ℕ=>n/2) hs
    omega
  · have hb' : 2≤y := by omega
    have hc' : 2≤z := by omega
    have hls : mn_L y z x=1 := by
      have hm := congrArg (fun n : ℕ=>n%2) (mn_F_cycle x y z)
      simp only [mn_F_mod] at hm
      omega
    have ho := mn_even_merge_target y z x hb' hc' hye hze hbc hls
    refine ⟨(x,y+z,0), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hb',hc',Or.inl rfl⟩)))), ?_⟩
    dsimp
    rw [mn_F_cycle x (y+z) 0, mn_H_cycle x y z]
    exact ho

private theorem mn_reachability (x y z k : ℕ) (hk : k < mn_F x y z) :
    ∃ q ∈ move x y z, mn_F q.1 q.2.1 q.2.2 = k := by
  by_cases h : k < 2 * mn_H x y z
  · exact mn_lower_blocks x y z k h
  · have hlt : mn_L x y z < 2 := by exact Nat.mod_lt _ (by decide)
    have hl : mn_L x y z = 1 := by unfold mn_F at hk; omega
    have he : k=2*mn_H x y z := by unfold mn_F at hk; omega
    rw [he]
    exact mn_last_value x y z hl

private theorem mn_grundy_formula (x y z : ℕ) : grundy x y z = mn_F x y z := by
  induction hn : size x y z using Nat.strong_induction_on generalizing x y z with
  | h n ih =>
    rw [mn_grundy_eq]
    have heq : {g | ∃ q ∈ move x y z, g = grundy q.1 q.2.1 q.2.2} =
        {g | ∃ q ∈ move x y z, g = mn_F q.1 q.2.1 q.2.2} := by
      ext g
      constructor <;> rintro ⟨q,hq,hg⟩ <;>
        have hi := ih (size q.1 q.2.1 q.2.2) (hn ▸ mn_move_decreases hq)
          q.1 q.2.1 q.2.2 rfl
      · exact ⟨q,hq,hg.trans hi⟩
      · exact ⟨q,hq,hg.trans hi.symm⟩
    rw [heq]
    have hnot : mn_F x y z ∉ {g | ∃ q ∈ move x y z, g = mn_F q.1 q.2.1 q.2.2} := by
      rintro ⟨q,hq,he⟩
      exact mn_exclusion x y z hq he.symm
    change sInf _ = mn_F x y z
    refine (csInf_eq_iff ⟨_,hnot⟩ _).2 ⟨hnot,?_⟩
    intro k hk
    by_contra hn
    obtain ⟨q,hq,he⟩ := mn_reachability x y z k (by omega)
    exact hk ⟨q,hq,he.symm⟩

private theorem mn_low_value_lt (x y z : ℕ) :
    (x%2 ^^^ y%2 ^^^ z%2) ^^^ (if mn_C (x/2) (y/2) (z/2) then 1 else 0) < 2 := by
  have hp : x%2 ^^^ y%2 ^^^ z%2 < 2^1 :=
    Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (by omega) (by omega)) (by omega)
  have hd : (if mn_C (x/2) (y/2) (z/2) then 1 else 0) < 2^1 := by
    split_ifs <;> omega
  exact Nat.xor_lt_two_pow hp hd

private theorem mn_exact_formula (x y z : ℕ) :
    grundy x y z = 2 * mn_H x y z +
      ((x%2 ^^^ y%2 ^^^ z%2) ^^^ (if mn_C (x/2) (y/2) (z/2) then 1 else 0)) := by
  have hb := mn_low_value_lt x y z
  have hxy := Nat.xor_mod_two_eq (m:=x%2) (n:=y%2)
  have hxyz := Nat.xor_mod_two_eq (m:=x%2 ^^^ y%2) (n:=z%2)
  have hp : x%2 ^^^ y%2 < 2^1 := Nat.xor_lt_two_pow (by omega) (by omega)
  have hp' : x%2 ^^^ y%2 ^^^ z%2 < 2^1 := Nat.xor_lt_two_pow hp (by omega)
  have hd := Nat.xor_mod_two_eq (m:=x%2 ^^^ y%2 ^^^ z%2)
    (n:=if mn_C (x/2) (y/2) (z/2) then 1 else 0)
  rw [mn_grundy_formula]
  unfold mn_F mn_L
  omega

theorem wishpool_solution : wishpool_target_prop := by
  intro x y z n
  have hv := mn_exact_formula x y z
  have hb := mn_low_value_lt x y z
  have hh : grundy x y z / 2 = (x ^^^ y ^^^ z)/2 := by
    rw [mn_xor_half]
    omega
  constructor <;> intro hg <;> rw [hg] at hh <;> omega
