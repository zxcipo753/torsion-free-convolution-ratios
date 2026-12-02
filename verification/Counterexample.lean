import Mathlib

namespace OMA.S_mo_303786

open Filter Topology

/-- The involution `α*(g) = conj(α(g⁻¹))` on `ℂ[G]`. -/
noncomputable def adj {G : Type} [Group G] (α : MonoidAlgebra ℂ G) : MonoidAlgebra ℂ G :=
  MonoidAlgebra.ofCoeff
    (Finsupp.mapRange star (star_zero ℂ) (Finsupp.mapDomain (fun g : G => g⁻¹) α.coeff))

def ConvergenceClaim : Prop := ∀ (G : Type) [Group G], (∀ g : G, g ≠ 1 → orderOf g = 0) →
    ∀ α : MonoidAlgebra ℂ G, 2 ≤ α.coeff.support.card → (adj α * α).coeff 1 = 1 →
    (∀ g : G, g ≠ 1 → ‖(adj α * α).coeff g‖ < 1) →
    ∀ g : G, g ≠ 1 → ∃ L : ℝ,
      Tendsto (fun n : ℕ => ‖((adj α * α) ^ n).coeff g‖ / ‖((adj α * α) ^ n).coeff 1‖)
        atTop (𝓝 L)

end OMA.S_mo_303786

/- LampGroups.lean -/
section

namespace MO303786

open scoped Classical

abbrev LampCoordinates := ℤ →₀ ℤ
abbrev CentralCoordinates := (ℤ × ℤ) →₀ ℤ

/-- The allowed commutators are indexed by pairs whose positive distance lies in D. -/
def Allowed (D : Set ℤ) (e : ℤ × ℤ) : Prop :=
  e.1 < e.2 ∧ e.2 - e.1 ∈ D

noncomputable def coupling (D : Set ℤ) (a b : LampCoordinates) : CentralCoordinates :=
  (Finsupp.mapRange (fun t : ℤ => t • b) (zero_smul ℤ b) a).uncurry.filter (Allowed D)

@[simp] theorem coupling_apply (D : Set ℤ) (a b : LampCoordinates) (e : ℤ × ℤ) :
    coupling D a b e = if Allowed D e then a e.1 * b e.2 else 0 := by
  simp only [coupling, Finsupp.filter_apply, Finsupp.uncurry_apply, Finsupp.mapRange_apply,
    Finsupp.smul_apply, zsmul_eq_mul]
  simp

theorem coupling_add_left (D : Set ℤ) (a b c : LampCoordinates) :
    coupling D (a+b) c = coupling D a c + coupling D b c := by
  ext e
  simp only [coupling_apply, Finsupp.add_apply]
  split_ifs <;> ring

theorem coupling_add_right (D : Set ℤ) (a b c : LampCoordinates) :
    coupling D a (b+c) = coupling D a b + coupling D a c := by
  ext e
  simp only [coupling_apply, Finsupp.add_apply]
  split_ifs <;> ring

@[simp] theorem coupling_zero_left (D : Set ℤ) (a : LampCoordinates) :
    coupling D 0 a = 0 := by
  ext e
  simp

@[simp] theorem coupling_zero_right (D : Set ℤ) (a : LampCoordinates) :
    coupling D a 0 = 0 := by
  ext e
  simp

@[simp] theorem coupling_neg_left (D : Set ℤ) (a b : LampCoordinates) :
    coupling D (-a) b = -coupling D a b := by
  ext e
  simp only [coupling_apply, Finsupp.neg_apply]
  split_ifs <;> ring

/-- A class-two group in which the central coordinates record the allowed commutators. -/
structure LampState (D : Set ℤ) where
  lamps : LampCoordinates
  central : CentralCoordinates

theorem LampState.ext {D} {x y : LampState D}
    (hL : x.lamps = y.lamps) (hC : x.central = y.central) : x = y := by
  cases x
  cases y
  congr

noncomputable instance (D : Set ℤ) : Group (LampState D) where
  one := ⟨0, 0⟩
  mul x y := ⟨x.lamps+y.lamps, x.central+y.central+coupling D x.lamps y.lamps⟩
  inv x := ⟨-x.lamps, -x.central+coupling D x.lamps x.lamps⟩
  mul_assoc x y z := by
    refine LampState.ext (add_assoc _ _ _) ?_
    change (x.central+y.central+coupling D x.lamps y.lamps)+z.central+
        coupling D (x.lamps+y.lamps) z.lamps =
      x.central+(y.central+z.central+coupling D y.lamps z.lamps)+
        coupling D x.lamps (y.lamps+z.lamps)
    rw [coupling_add_left, coupling_add_right]
    abel
  one_mul x := by
    refine LampState.ext (zero_add _) ?_
    change 0+x.central+coupling D 0 x.lamps = x.central
    simp
  mul_one x := by
    refine LampState.ext (add_zero _) ?_
    change x.central+0+coupling D x.lamps 0 = x.central
    simp
  inv_mul_cancel x := by
    refine LampState.ext (neg_add_cancel _) ?_
    change (-x.central+coupling D x.lamps x.lamps)+x.central+
      coupling D (-x.lamps) x.lamps = 0
    rw [coupling_neg_left]
    abel

@[simp] theorem lamps_one {D} : (1 : LampState D).lamps = 0 := rfl
@[simp] theorem central_one {D} : (1 : LampState D).central = 0 := rfl
@[simp] theorem lamps_mul {D} (x y : LampState D) : (x*y).lamps = x.lamps+y.lamps := rfl
@[simp] theorem central_mul {D} (x y : LampState D) :
    (x*y).central = x.central+y.central+coupling D x.lamps y.lamps := rfl

private def intTranslation (k : ℤ) : ℤ ≃ ℤ where
  toFun i := i+k
  invFun i := i-k
  left_inv i := by change i+k-k = i; omega
  right_inv i := by change i-k+k = i; omega

noncomputable def shiftLamps (k : ℤ) (u : LampCoordinates) : LampCoordinates :=
  u.equivMapDomain (intTranslation k)

noncomputable def shiftCentral (k : ℤ) (v : CentralCoordinates) : CentralCoordinates :=
  v.equivMapDomain ((intTranslation k).prodCongr (intTranslation k))

@[simp] theorem shiftLamps_apply (k : ℤ) (u : LampCoordinates) (i : ℤ) :
    shiftLamps k u i = u (i-k) := rfl

@[simp] theorem shiftCentral_apply (k : ℤ) (v : CentralCoordinates) (e : ℤ × ℤ) :
    shiftCentral k v e = v (e.1-k,e.2-k) := by
  cases e
  rfl

private theorem allowed_translate (D : Set ℤ) (k : ℤ) (e : ℤ × ℤ) :
    Allowed D (e.1-k,e.2-k) ↔ Allowed D e := by
  have he : e.2-k-(e.1-k) = e.2-e.1 := by omega
  have hl : e.1-k < e.2-k ↔ e.1<e.2 := by omega
  simp [Allowed, he, hl]

theorem shift_coupling (D : Set ℤ) (k : ℤ) (a b : LampCoordinates) :
    shiftCentral k (coupling D a b) = coupling D (shiftLamps k a) (shiftLamps k b) := by
  ext e
  simp [allowed_translate]

/-- Translation of all lamp and pair indices is a group automorphism. -/
noncomputable def shiftAut (D : Set ℤ) (k : ℤ) : MulAut (LampState D) where
  toFun x := ⟨shiftLamps k x.lamps, shiftCentral k x.central⟩
  invFun x := ⟨shiftLamps (-k) x.lamps, shiftCentral (-k) x.central⟩
  left_inv x := by
    apply LampState.ext <;> ext e <;> simp
  right_inv x := by
    apply LampState.ext <;> ext e <;> simp
  map_mul' x y := by
    apply LampState.ext
    · ext i
      simp
    · change shiftCentral k (x.central+y.central+coupling D x.lamps y.lamps) =
        shiftCentral k x.central + shiftCentral k y.central +
          coupling D (shiftLamps k x.lamps) (shiftLamps k y.lamps)
      rw [← shift_coupling]
      ext e
      simp

noncomputable def shiftAction (D : Set ℤ) : Multiplicative ℤ →* MulAut (LampState D) where
  toFun k := shiftAut D k.toAdd
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply LampState.ext <;> ext e <;> simp [shiftAut]
  map_mul' k h := by
    apply MulEquiv.ext
    intro x
    apply LampState.ext
    · ext i
      change x.lamps (i-(k.toAdd+h.toAdd)) = x.lamps (i-k.toAdd-h.toAdd)
      congr 1
      omega
    · ext e
      change x.central (e.1-(k.toAdd+h.toAdd),e.2-(k.toAdd+h.toAdd)) =
        x.central (e.1-k.toAdd-h.toAdd,e.2-k.toAdd-h.toAdd)
      have hpair : (e.1-(k.toAdd+h.toAdd),e.2-(k.toAdd+h.toAdd)) =
          (e.1-k.toAdd-h.toAdd,e.2-k.toAdd-h.toAdd) := by
        apply Prod.ext <;> dsimp <;> omega
      rw [hpair]

abbrev LampGroup (D : Set ℤ) := LampState D ⋊[shiftAction D] Multiplicative ℤ

noncomputable def positionStep (D : Set ℤ) : LampGroup D :=
  SemidirectProduct.inr (Multiplicative.ofAdd 1)

noncomputable def lampStep (D : Set ℤ) : LampGroup D :=
  SemidirectProduct.inl ⟨Finsupp.single 0 1, 0⟩

@[simp] theorem lamps_pow {D} (x : LampState D) (n : ℕ) :
    (x^n).lamps = n • x.lamps := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ, lamps_mul, ih, succ_nsmul]

theorem central_pow_of_lamps_zero {D} (x : LampState D) (hx : x.lamps = 0) (n : ℕ) :
    (x^n).central = n • x.central := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ, central_mul, ih, hx, coupling_zero_right, add_zero, succ_nsmul]

theorem lampState_eq_one_of_pow {D} (x : LampState D) {n : ℕ} (hn : 0 < n)
    (he : x^n = 1) : x = 1 := by
  have hl : n • x.lamps = 0 := by simpa using congrArg LampState.lamps he
  have h0 : x.lamps = 0 := by
    ext i
    have hi := congrArg (fun f : LampCoordinates => f i) hl
    change (n : ℤ) * x.lamps i = 0 at hi
    exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast hn.ne')
  have hc : n • x.central = 0 := by
    simpa only [central_pow_of_lamps_zero x h0, central_one] using congrArg LampState.central he
  apply LampState.ext h0
  ext e
  have hi := congrArg (fun f : CentralCoordinates => f e) hc
  change (n : ℤ) * x.central e = 0 at hi
  exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast hn.ne')

theorem lampGroup_eq_one_of_pow {D} (x : LampGroup D) {n : ℕ} (hn : 0 < n)
    (he : x^n = 1) : x = 1 := by
  have hRight : x.right ^ n = 1 := by
    simpa only [map_pow, map_one, SemidirectProduct.rightHom_eq_right] using
      congrArg (⇑(SemidirectProduct.rightHom : LampGroup D →* Multiplicative ℤ)) he
  have hR : x.right = 1 := (pow_eq_one_iff_left hn.ne').mp hRight
  have hx : x = SemidirectProduct.inl x.left := SemidirectProduct.ext rfl hR
  have hLeft : x.left^n = 1 := by
    apply (SemidirectProduct.inl_injective (φ := shiftAction D))
    simp only [map_pow, map_one]
    exact (congrArg (fun y : LampGroup D => y^n) hx).symm.trans he
  exact SemidirectProduct.ext (lampState_eq_one_of_pow x.left hn hLeft) hR

theorem lampGroup_orderOf_eq_zero {D} {x : LampGroup D} (hx : x ≠ 1) : orderOf x = 0 :=
  orderOf_eq_zero_iff'.mpr (fun _ hn he => hx (lampGroup_eq_one_of_pow x hn he))

end MO303786

end

/- LampCommutators.lean -/
section

namespace MO303786

open scoped Classical

noncomputable def pointLamp (D : Set ℤ) (i : ℤ) : LampState D :=
  ⟨Finsupp.single i 1, 0⟩

noncomputable def pointCentral (D : Set ℤ) (e : ℤ × ℤ) : LampState D :=
  ⟨0, Finsupp.single e 1⟩

noncomputable def lampAt (D : Set ℤ) (i : ℤ) : LampGroup D :=
  SemidirectProduct.inl (pointLamp D i)

noncomputable def markAt (D : Set ℤ) (e : ℤ × ℤ) : LampGroup D :=
  SemidirectProduct.inl (pointCentral D e)

theorem shift_pointLamp (D : Set ℤ) (k i : ℤ) :
    shiftAut D k (pointLamp D i) = pointLamp D (i+k) := by
  apply LampState.ext
  · ext j
    change (Finsupp.single i (1 : ℤ)) (j-k) = (Finsupp.single (i+k) (1 : ℤ)) j
    have h : i = j-k ↔ i+k = j := by omega
    simp [Finsupp.single_apply, h]
  · ext e
    simp [shiftAut, pointLamp]

theorem lampAt_conjugate (D : Set ℤ) (i : ℤ) :
    lampAt D i = (positionStep D)^i * lampStep D * (positionStep D)^(-i) := by
  have hposition (j : ℤ) :
      (positionStep D)^j = SemidirectProduct.inr (Multiplicative.ofAdd j) := by
    rw [positionStep, ← map_zpow]
    congr 1
    change Multiplicative.ofAdd (j • (1 : ℤ)) = _
    simp
  rw [hposition i, hposition (-i)]
  change SemidirectProduct.inl (pointLamp D i) = SemidirectProduct.inr (Multiplicative.ofAdd i) *
    SemidirectProduct.inl (pointLamp D 0) * SemidirectProduct.inr (Multiplicative.ofAdd i)⁻¹
  rw [← SemidirectProduct.inl_aut]
  change SemidirectProduct.inl (pointLamp D i) =
    SemidirectProduct.inl (shiftAut D i (pointLamp D 0))
  rw [shift_pointLamp, zero_add]

private theorem coupling_point_of_allowed (D : Set ℤ) (i j : ℤ) (h : Allowed D (i,j)) :
    coupling D (Finsupp.single i 1) (Finsupp.single j 1) = Finsupp.single (i,j) 1 := by
  ext e
  by_cases he : e = (i,j)
  · subst e
    simp [h]
  · have hd : ¬ (i = e.1 ∧ j = e.2) := by
      intro heq
      exact he (Prod.ext heq.1.symm heq.2.symm)
    simp only [coupling_apply, Finsupp.single_apply, if_neg (Ne.symm he)]
    split_ifs with hAllowed hi hj <;> simp_all

private theorem coupling_point_of_not_allowed (D : Set ℤ) (i j : ℤ)
    (h : ¬ Allowed D (i,j)) :
    coupling D (Finsupp.single i 1) (Finsupp.single j 1) = 0 := by
  ext e
  by_cases he : e = (i,j)
  · subst e
    simp [h]
  · have hd : ¬ (i = e.1 ∧ j = e.2) := by
      intro heq
      exact he (Prod.ext heq.1.symm heq.2.symm)
    simp only [coupling_apply, Finsupp.single_apply, Finsupp.zero_apply]
    split_ifs with hAllowed hi hj <;> simp_all

theorem markAt_eq_commutator (D : Set ℤ) (i j : ℤ) (h : Allowed D (i,j)) :
    markAt D (i,j) = lampAt D i * lampAt D j * (lampAt D i)⁻¹ * (lampAt D j)⁻¹ := by
  have hr : ¬ Allowed D (j,i) := fun hj => (not_lt_of_gt h.1) hj.1
  have hrel : pointLamp D i * pointLamp D j =
      pointCentral D (i,j) * (pointLamp D j * pointLamp D i) := by
    apply LampState.ext
    · simp [pointLamp, pointCentral, add_comm]
    · simp only [pointLamp, pointCentral, central_mul, lamps_mul, coupling_zero_left,
        coupling_point_of_allowed D i j h, coupling_point_of_not_allowed D j i hr, zero_add, add_zero]
  have hrel' : lampAt D i * lampAt D j = markAt D (i,j) * (lampAt D j * lampAt D i) := by
    simpa only [map_mul, lampAt, markAt] using congrArg
      (⇑(SemidirectProduct.inl : LampState D →* LampGroup D)) hrel
  rw [hrel']
  simp [mul_assoc]

/-- In the frame of the current position, right multiplication by a marked
commutator increments one fixed integer coordinate. -/
noncomputable def frameCentral {D} (x : LampGroup D) : CentralCoordinates :=
  shiftCentral (-x.right.toAdd) x.left.central

theorem markAt_keeps_position {D} (x : LampGroup D) (e : ℤ × ℤ) :
    (x * markAt D e).right = x.right := by simp [markAt]

theorem markAt_keeps_lamps {D} (x : LampGroup D) (e : ℤ × ℤ) :
    (x * markAt D e).left.lamps = x.left.lamps := by
  rw [markAt, SemidirectProduct.mul_left, SemidirectProduct.left_inl, lamps_mul]
  change x.left.lamps + shiftLamps x.right.toAdd 0 = x.left.lamps
  ext i
  simp

theorem frameCentral_markAt {D} (x : LampGroup D) (e : ℤ × ℤ) :
    frameCentral (x * markAt D e) = frameCentral x + Finsupp.single e 1 := by
  rw [frameCentral, markAt_keeps_position, markAt, SemidirectProduct.mul_left,
    SemidirectProduct.left_inl, central_mul]
  let k := x.right.toAdd
  have hzero : shiftLamps k 0 = 0 := by
    ext i
    simp
  change shiftCentral (-k) (x.left.central + shiftCentral k (Finsupp.single e 1) +
    coupling D x.left.lamps (shiftLamps k 0)) =
    shiftCentral (-k) x.left.central + Finsupp.single e 1
  simp only [hzero, coupling_zero_right, add_zero]
  ext p
  simp

end MO303786

end

/- TentProfile.lean -/
section

namespace MO303786

open scoped BigOperators

/-- A tent with integer coordinate base and support in the radius-2R interval. -/
def heatTent (R : ℕ) (x : ℤ) : ℝ := max 0 (2 * (R : ℝ) - |(x : ℝ)|)

noncomputable def heatTentInterval (R : ℕ) : Finset ℤ :=
  Finset.Icc (-(2 * (R : ℤ))) (2 * (R : ℤ))

theorem heatTent_nonneg (R : ℕ) (x : ℤ) : 0 ≤ heatTent R x := le_max_left _ _

theorem heatTent_zero_of_not_mem (R : ℕ) (x : ℤ) (hx : x ∉ heatTentInterval R) :
    heatTent R x = 0 := by
  unfold heatTent
  apply max_eq_left
  simp only [heatTentInterval, Finset.mem_Icc, not_and_or, not_le] at hx
  rw [sub_nonpos, le_abs]
  rcases hx with h | h
  · right
    have h' : 2 * (R : ℤ) ≤ -x := by omega
    exact_mod_cast h'
  · left
    exact_mod_cast h.le

theorem heatTent_diff_le (R : ℕ) (x y : ℤ) :
    |heatTent R x - heatTent R y| ≤ |((x - y : ℤ) : ℝ)| := by
  push_cast
  have hmain (a b : ℤ) :
      heatTent R a ≤ heatTent R b + |((a : ℝ) - (b : ℝ))| := by
    unfold heatTent
    refine max_le (by positivity) ?_
    have hab := abs_sub_abs_le_abs_sub (b : ℝ) (a : ℝ)
    rw [abs_sub_comm (b : ℝ) (a : ℝ)] at hab
    linarith only [hab, le_max_right 0 (2 * (R : ℝ) - |(b : ℝ)|)]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h := hmain y x
    rw [abs_sub_comm (y : ℝ) (x : ℝ)] at h
    linarith only [h]
  · linarith only [hmain x y]

theorem heatTent_succ_sq_le (R : ℕ) (x : ℤ) :
    (heatTent R (x+1) - heatTent R x)^2 ≤ 1 := by
  have h := heatTent_diff_le R (x+1) x
  norm_num at h
  have h' := abs_le.mp h
  have hnonneg : 0 ≤ 1 + (heatTent R (x+1) - heatTent R x) := by linarith only [h'.1]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h'.2) hnonneg]

theorem heatTent_sq_sum_ge (R : ℕ) :
    (R : ℝ)^3 ≤ ∑ x ∈ heatTentInterval R, (heatTent R x)^2 := by
  let core : Finset ℤ := Finset.Icc 0 (R : ℤ)
  have hcore : core ⊆ heatTentInterval R := by
    intro x hx
    have h := Finset.mem_Icc.mp hx
    apply Finset.mem_Icc.mpr
    omega
  have hcard : core.card = R + 1 := by
    simp [core, Int.card_Icc, Int.toNat_add]
  have hsum : ((R + 1 : ℕ) : ℝ) * (R : ℝ)^2 ≤ ∑ x ∈ core, (heatTent R x)^2 := by
    rw [← hcard]
    have hconst : (core.card : ℝ) * (R : ℝ)^2 = ∑ _x ∈ core, (R : ℝ)^2 := by
      simp [nsmul_eq_mul]
    rw [hconst]
    apply Finset.sum_le_sum
    intro x hx
    obtain ⟨hzero, hsmall⟩ := Finset.mem_Icc.mp hx
    have hxnonneg : 0 ≤ (x : ℝ) := by exact_mod_cast hzero
    have hxr : (x : ℝ) ≤ (R : ℝ) := by exact_mod_cast hsmall
    have hlin : (R : ℝ) ≤ heatTent R x := by
      apply le_max_of_le_right
      rw [abs_of_nonneg hxnonneg]
      linarith
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hlin 2
  have hmono := Finset.sum_le_sum_of_subset_of_nonneg hcore
    (fun x _ _ ↦ sq_nonneg (heatTent R x))
  have hfirst : (R : ℝ)^3 ≤ ((R + 1 : ℕ) : ℝ) * (R : ℝ)^2 := by
    push_cast
    nlinarith [sq_nonneg (R : ℝ)]
  exact hfirst.trans (hsum.trans hmono)

theorem heatTent_headStep_sq_sum_le (R : ℕ) :
    ∑ x ∈ Finset.Icc (-(2 * (R : ℤ)) - 1) (2 * (R : ℤ)),
      (heatTent R (x+1) - heatTent R x)^2 ≤ 4 * (R : ℝ) + 2 := by
  let indices : Finset ℤ := Finset.Icc (-(2 * (R : ℤ)) - 1) (2 * (R : ℤ))
  change ∑ x ∈ indices, (heatTent R (x+1) - heatTent R x)^2 ≤ _
  have hcard : indices.card = 4*R+2 := by
    simp only [indices, Int.card_Icc]
    omega
  calc
    _ ≤ ∑ _x ∈ indices, (1 : ℝ) := Finset.sum_le_sum (fun x _ ↦ heatTent_succ_sq_le R x)
    _ = _ := by simp [hcard]

theorem heatTent_headStep_sq_sum_le_ratio (R : ℕ) (hR : 0 < R) :
    ∑ x ∈ Finset.Icc (-(2 * (R : ℤ)) - 1) (2 * (R : ℤ)),
      (heatTent R (x+1) - heatTent R x)^2 ≤
      (6 / (R : ℝ)^2) * ∑ x ∈ heatTentInterval R, (heatTent R x)^2 := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  have hr1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  apply (heatTent_headStep_sq_sum_le R).trans
  calc
    _ ≤ (6 : ℝ) * R := by linarith
    _ = (6 / (R : ℝ)^2) * (R : ℝ)^3 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (heatTent_sq_sum_ge R) (by positivity)

/-- The tent loses at most 3/R² of its squared norm in the one-step shift pairing. -/
theorem heatTent_correlation_ge (R : ℕ) (hR : 0 < R) :
    (1 - 3 / (R : ℝ)^2) * (∑ x ∈ heatTentInterval R, (heatTent R x)^2) ≤
      ∑ x ∈ heatTentInterval R, heatTent R x * heatTent R (x+1) := by
  let T : Finset ℤ := Finset.Icc (-(2 * (R : ℤ)) - 1) (2 * (R : ℤ))
  let U : Finset ℤ := Finset.Icc (-(2 * (R : ℤ))) (2 * (R : ℤ) + 1)
  let shift : ℤ ↪ ℤ := ⟨fun x ↦ x+1, fun a b h ↦ by
    change a+1 = b+1 at h
    omega⟩
  have hIT : heatTentInterval R ⊆ T := by
    intro x hx
    have h := Finset.mem_Icc.mp hx
    exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
  have hIU : heatTentInterval R ⊆ U := by
    intro x hx
    have h := Finset.mem_Icc.mp hx
    exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
  have hTU : T.map shift = U := by
    ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h := Finset.mem_Icc.mp hy
      apply Finset.mem_Icc.mpr
      change -(2*(R:ℤ)) ≤ y+1 ∧ y+1 ≤ 2*(R:ℤ)+1
      omega
    · intro hx
      have h := Finset.mem_Icc.mp hx
      refine ⟨x-1, Finset.mem_Icc.mpr ?_, ?_⟩
      · omega
      · change (x-1)+1 = x
        omega
  have hT0 : (∑ x ∈ T, (heatTent R x)^2) = ∑ x ∈ heatTentInterval R, (heatTent R x)^2 :=
    (Finset.sum_subset hIT (fun x _ hx ↦ by simp [heatTent_zero_of_not_mem R x hx])).symm
  have hT1 : (∑ x ∈ T, (heatTent R (x+1))^2) = ∑ x ∈ heatTentInterval R, (heatTent R x)^2 := by
    calc
      _ = ∑ x ∈ T.map shift, (heatTent R x)^2 := (Finset.sum_map _ _ _).symm
      _ = ∑ x ∈ U, (heatTent R x)^2 := by rw [hTU]
      _ = _ := (Finset.sum_subset hIU (fun x _ hx ↦ by simp [heatTent_zero_of_not_mem R x hx])).symm
  have hTc : (∑ x ∈ T, heatTent R x * heatTent R (x+1)) =
      ∑ x ∈ heatTentInterval R, heatTent R x * heatTent R (x+1) :=
    (Finset.sum_subset hIT (fun x _ hx ↦ by simp [heatTent_zero_of_not_mem R x hx])).symm
  have hid :
      (∑ x ∈ T, (heatTent R (x+1) - heatTent R x)^2) =
        2 * (∑ x ∈ heatTentInterval R, (heatTent R x)^2) -
        2 * (∑ x ∈ heatTentInterval R, heatTent R x * heatTent R (x+1)) := by
    have hterm (x : ℤ) : (heatTent R (x+1) - heatTent R x)^2 =
        (heatTent R (x+1))^2 + (heatTent R x)^2 - 2 * (heatTent R x * heatTent R (x+1)) := by
      ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hT0, hT1, hTc]
    ring
  have h := heatTent_headStep_sq_sum_le_ratio R hR
  change (∑ x ∈ T, (heatTent R (x+1) - heatTent R x)^2) ≤ _ at h
  rw [hid] at h
  let S := ∑ x ∈ heatTentInterval R, (heatTent R x)^2
  have hrw : (1 - 3 / (R : ℝ)^2) * S = S - (6 / (R : ℝ)^2) * S / 2 := by ring
  change (1 - 3 / (R : ℝ)^2) * S ≤ _
  rw [hrw]
  exact (sub_le_iff_le_add').mpr (by linarith only [h])

end MO303786

end

/- UniformBox.lean -/
section

namespace MO303786

open scoped BigOperators

/-- The exact number of configurations whose i-th coordinate lies in a prescribed subset. -/
theorem coordinate_filter_card {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (D : ι → Finset A) (i : ι) {B : Finset A} (hB : B ⊆ D i) :
    ((Fintype.piFinset D).filter (fun f ↦ f i ∈ B)).card =
      B.card * ∏ j ∈ (Finset.univ.erase i), (D j).card := by
  rw [← Fintype.piFinset_update_eq_filter_piFinset_mem D i hB, Fintype.card_piFinset]
  rw [← Finset.mul_prod_erase _ (fun j ↦ (Function.update D i B j).card) (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The union bound for the fraction of configurations with at least one bad coordinate. -/
theorem bad_coordinate_card_mul_le {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (D B : ι → Finset A) (M : ℕ) (hB : ∀ i, B i ⊆ D i)
    (hcount : ∀ i, M * (B i).card ≤ (D i).card) :
    M * ((Fintype.piFinset D).filter (fun f ↦ ∃ i, f i ∈ B i)).card ≤
      Fintype.card ι * (Fintype.piFinset D).card := by
  classical
  let bad (i : ι) := (Fintype.piFinset D).filter (fun f ↦ f i ∈ B i)
  have hcover : ((Fintype.piFinset D).filter (fun f ↦ ∃ i, f i ∈ B i)) =
      Finset.univ.biUnion bad := by
    ext f
    simp [bad, and_comm]
  have hlocal (i : ι) : M * (bad i).card ≤ (Fintype.piFinset D).card := by
    rw [coordinate_filter_card D i (hB i), ← mul_assoc, Fintype.card_piFinset]
    exact (Nat.mul_le_mul_right _ (hcount i)).trans_eq
      (Finset.mul_prod_erase _ (fun j ↦ (D j).card) (Finset.mem_univ i))
  rw [hcover]
  calc
    _ ≤ M * ∑ i, (bad i).card := Nat.mul_le_mul_left _ (Finset.card_biUnion_le)
    _ = ∑ i, M * (bad i).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : ι, (Fintype.piFinset D).card := Finset.sum_le_sum (fun i _ ↦ hlocal i)
    _ = _ := by simp

end MO303786

end

/- LampBox.lean -/
section

namespace MO303786

open scoped Classical BigOperators

/-- Central box coordinates have both sites in the tent interval. -/
noncomputable def boxPairs (D : Set ℤ) (R : ℕ) : Finset (ℤ × ℤ) :=
  (heatTentInterval R ×ˢ heatTentInterval R).filter (Allowed D)

theorem mem_boxPairs {D : Set ℤ} {R : ℕ} {e : ℤ × ℤ} :
    e ∈ boxPairs D R ↔
      e.1 ∈ heatTentInterval R ∧ e.2 ∈ heatTentInterval R ∧ Allowed D e := by
  simp [boxPairs, and_assoc]

abbrev BoxIndex (D : Set ℤ) (R : ℕ) :=
  (heatTentInterval R : Type) ⊕ (boxPairs D R : Type)

private noncomputable def fillCoordinates {α : Type*} (J : Finset α)
    (f : ↥J → ℤ) : α →₀ ℤ :=
  Finsupp.onFinset J (fun i ↦ if hi : i ∈ J then f ⟨i, hi⟩ else 0)
    (fun i hi ↦ by
      by_contra hn
      exact hi (dif_neg hn))

@[simp] private theorem fillCoordinates_apply {α : Type*} (J : Finset α)
    (f : ↥J → ℤ) (i : α) :
    fillCoordinates J f i = if hi : i ∈ J then f ⟨i, hi⟩ else 0 := by
  rfl

/-- Encode the array of coordinates as a lamp element, extending by zero. -/
noncomputable def lampBoxArray (D : Set ℤ) (R : ℕ) : (BoxIndex D R → ℤ) ↪ LampState D where
  toFun f := ⟨fillCoordinates (heatTentInterval R) (fun i ↦ f (.inl i)),
    fillCoordinates (boxPairs D R) (fun e ↦ f (.inr e))⟩
  inj' := by
    intro f g h
    funext i
    rcases i with i | e
    · have hm := congrArg (fun x : LampState D ↦ x.lamps i.val) h
      simpa [i.property] using hm
    · have hm := congrArg (fun x : LampState D ↦ x.central e.val) h
      simpa [e.property] using hm

@[simp] theorem lampBoxArray_lamps (D : Set ℤ) (R : ℕ) (f : BoxIndex D R → ℤ) (i : ℤ) :
    (lampBoxArray D R f).lamps i =
      if h : i ∈ heatTentInterval R then f (.inl ⟨i,h⟩) else 0 := by
  change fillCoordinates (heatTentInterval R) (fun j ↦ f (.inl j)) i = _
  rw [fillCoordinates_apply]
  split_ifs <;> rfl

@[simp] theorem lampBoxArray_central (D : Set ℤ) (R : ℕ) (f : BoxIndex D R → ℤ)
    (e : ℤ × ℤ) :
    (lampBoxArray D R f).central e = if h : e ∈ boxPairs D R then f (.inr ⟨e,h⟩) else 0 := by
  change fillCoordinates (boxPairs D R) (fun j ↦ f (.inr j)) e = _
  rw [fillCoordinates_apply]
  split_ifs <;> rfl

noncomputable def signedInterval (M : ℕ) : Finset ℤ :=
  Finset.Icc (-(M : ℤ)) (M : ℤ)

theorem mem_signedInterval {M : ℕ} {x : ℤ} : x ∈ signedInterval M ↔ |x| ≤ (M : ℤ) := by
  rw [signedInterval, Finset.mem_Icc, abs_le]

theorem signedInterval_card (M : ℕ) : (signedInterval M).card = 2*M+1 := by
  rw [signedInterval, Int.card_Icc]
  omega

noncomputable def tapeBounds (D : Set ℤ) (R M N : ℕ) : BoxIndex D R → Finset ℤ
  | .inl _ => signedInterval M
  | .inr _ => signedInterval N

noncomputable def tapeRectangle (D : Set ℤ) (R M N : ℕ) : Finset (LampState D) :=
  (Fintype.piFinset (tapeBounds D R M N)).map (lampBoxArray D R)

noncomputable def tapeBox (D : Set ℤ) (R M : ℕ) : Finset (LampState D) :=
  tapeRectangle D R M (M^2)

noncomputable def tapeCore (D : Set ℤ) (R M : ℕ) : Finset (LampState D) :=
  tapeRectangle D R (M-1) (M^2-M)

theorem tapeBox_card (D : Set ℤ) (R M : ℕ) :
    (tapeBox D R M).card =
      (2*M+1)^(heatTentInterval R).card * (2*M^2+1)^(boxPairs D R).card := by
  rw [tapeBox, tapeRectangle, Finset.card_map, Fintype.card_piFinset, Fintype.prod_sum_type]
  simp [tapeBounds, signedInterval_card]

private theorem exists_boxArray {D : Set ℤ} {R : ℕ} (x : LampState D)
    (hl : ∀ i, i ∉ heatTentInterval R → x.lamps i = 0)
    (hc : ∀ e, e ∉ boxPairs D R → x.central e = 0) :
    ∃ f : BoxIndex D R → ℤ, lampBoxArray D R f = x := by
  refine ⟨Sum.elim (fun i ↦ x.lamps i.val) (fun e ↦ x.central e.val), ?_⟩
  apply LampState.ext
  · ext i
    by_cases hi : i ∈ heatTentInterval R
    · simp [hi]
    · simp [hi, hl i hi]
  · ext e
    by_cases he : e ∈ boxPairs D R
    · simp [he]
    · simp [he, hc e he]

theorem mem_tapeRectangle_iff {D : Set ℤ} {R M N : ℕ} {x : LampState D} :
    x ∈ tapeRectangle D R M N ↔
      (∀ i, i ∉ heatTentInterval R → x.lamps i = 0) ∧
      (∀ e, e ∉ boxPairs D R → x.central e = 0) ∧
      (∀ i, |x.lamps i| ≤ (M : ℤ)) ∧
      (∀ e, |x.central e| ≤ (N : ℤ)) := by
  constructor
  · intro hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hx
    have hf' := Fintype.mem_piFinset.mp hf
    refine ⟨fun i hi ↦ by simp [hi], fun e he ↦ by simp [he], ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ heatTentInterval R
      · simpa [hi] using (mem_signedInterval.mp (hf' (.inl ⟨i,hi⟩)))
      · simp [hi]
    · intro e
      by_cases he : e ∈ boxPairs D R
      · simpa [he] using (mem_signedInterval.mp (hf' (.inr ⟨e,he⟩)))
      · simp [he]
  · rintro ⟨hl, hc, hM, hM2⟩
    obtain ⟨f, rfl⟩ := exists_boxArray x hl hc
    apply Finset.mem_map.mpr
    refine ⟨f, Fintype.mem_piFinset.mpr ?_, rfl⟩
    rintro (i | e)
    · exact mem_signedInterval.mpr (by simpa [i.property] using hM i.val)
    · exact mem_signedInterval.mpr (by simpa [e.property] using hM2 e.val)

private theorem signedInterval_subset {a b : ℕ} (h : a ≤ b) :
    signedInterval a ⊆ signedInterval b := fun _ hx ↦
  mem_signedInterval.mpr ((mem_signedInterval.mp hx).trans (Nat.cast_le.mpr h))

theorem tapeExterior_mul_card_le (D : Set ℤ) (R M : ℕ) (hM : 0 < M) :
    M * (tapeBox D R M \ tapeCore D R M).card ≤
      Fintype.card (BoxIndex D R) * (tapeBox D R M).card := by
  classical
  let outer := tapeBounds D R M (M^2)
  let inner := tapeBounds D R (M-1) (M^2-M)
  have hii : ∀ i, inner i ⊆ outer i := by
    rintro (i | e)
    · exact signedInterval_subset (Nat.sub_le _ _)
    · exact signedInterval_subset (Nat.sub_le _ _)
  have hb (i : BoxIndex D R) : M * (outer i \ inner i).card ≤ (outer i).card := by
    rw [Finset.card_sdiff_of_subset (hii i)]
    rcases i with i | e
    · change M * ((signedInterval M).card - (signedInterval (M-1)).card) ≤
        (signedInterval M).card
      simp only [signedInterval_card]
      have hs : 2*M+1 - (2*(M-1)+1) = 2 := by omega
      rw [hs]
      omega
    · change M * ((signedInterval (M^2)).card - (signedInterval (M^2-M)).card) ≤
        (signedInterval (M^2)).card
      simp only [signedInterval_card]
      have hpow : M ≤ M^2 := by nlinarith
      have hs : 2*M^2+1 - (2*(M^2-M)+1) = 2*M := by omega
      rw [hs]
      nlinarith
  have hE := bad_coordinate_card_mul_le outer (fun i ↦ outer i \ inner i) M
    (fun i ↦ Finset.sdiff_subset) hb
  have hset : (Fintype.piFinset outer) \ (Fintype.piFinset inner) =
      ((Fintype.piFinset outer).filter (fun f ↦ ∃ i, f i ∈ outer i \ inner i)) := by
    ext f
    simp only [Finset.mem_sdiff, Finset.mem_filter, Fintype.mem_piFinset, not_forall]
    exact and_congr_right fun h ↦
      ⟨fun ⟨i, hi⟩ ↦ ⟨i, h i, hi⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩
  change M * (((Fintype.piFinset outer).map (lampBoxArray D R) \
      (Fintype.piFinset inner).map (lampBoxArray D R)).card) ≤
      Fintype.card (BoxIndex D R) * ((Fintype.piFinset outer).map (lampBoxArray D R)).card
  rwa [← Finset.map_sdiff, Finset.card_map, Finset.card_map, hset]

/-- Every tape in the smaller box stays in the full box after the lamp at s is incremented. -/
theorem pointLamp_preserves_tapeCore {D : Set ℤ} {R M : ℕ} {x : LampState D} {s : ℤ}
    (hM : 0 < M) (hx : x ∈ tapeCore D R M) (hs : s ∈ heatTentInterval R) :
    x * pointLamp D s ∈ tapeBox D R M := by
  obtain ⟨hl, hc, hwidthL, hwidthC⟩ := mem_tapeRectangle_iff.mp hx
  have hpow : M ≤ M^2 := by nlinarith
  have hwidthL' (i : ℤ) : |x.lamps i| ≤ (M : ℤ)-1 := by
    simpa [Int.natCast_sub (show 1 ≤ M by omega)] using hwidthL i
  have hwidthC' (e : ℤ × ℤ) : |x.central e| ≤ ((M : ℤ)^2-M) := by
    simpa [Int.natCast_sub hpow] using hwidthC e
  have hb (i : ℤ) : |(Finsupp.single s (1 : ℤ)) i| ≤ 1 := by
    simp only [Finsupp.single_apply]
    split_ifs <;> norm_num
  apply mem_tapeRectangle_iff.mpr
  simp only [lamps_mul, central_mul, pointLamp, Finsupp.add_apply, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hne : s ≠ i := fun h ↦ hi (h ▸ hs)
    simp [hl i hi, hne]
  · intro e he
    rw [hc e he, zero_add, coupling_apply]
    by_cases had : Allowed D e
    · rw [if_pos had]
      by_cases hne : s = e.2
      · have hei : e.1 ∉ heatTentInterval R := by
          intro h
          exact he (mem_boxPairs.mpr ⟨h, hne ▸ hs, had⟩)
        rw [hl e.1 hei, zero_mul]
      · simp [hne]
    · exact if_neg had
  · intro i
    have hh := (abs_add_le (x.lamps i) (Finsupp.single s 1 i)).trans
      (add_le_add (hwidthL' i) (hb i))
    omega
  · intro e
    have hM' : (0 : ℤ) ≤ M := Int.natCast_nonneg _
    have hterm : |coupling D x.lamps (Finsupp.single s 1) e| ≤ (M : ℤ) := by
      rw [coupling_apply]
      split_ifs with he
      · rw [abs_mul]
        calc
          _ ≤ (M : ℤ) * 1 := mul_le_mul (by linarith [hwidthL' e.1]) (hb e.2)
            (abs_nonneg _) hM'
          _ = _ := mul_one _
      · simp
    push_cast
    have hh := (abs_add_le (x.central e) (coupling D x.lamps (Finsupp.single s 1) e)).trans
      (add_le_add (hwidthC' e) hterm)
    linarith

theorem tapeCore_subset_tapeBox (D : Set ℤ) (R M : ℕ) : tapeCore D R M ⊆ tapeBox D R M := by
  intro x hx
  obtain ⟨hl, hc, hM, hN⟩ := mem_tapeRectangle_iff.mp hx
  exact mem_tapeRectangle_iff.mpr ⟨hl, hc,
    fun i ↦ (hM i).trans (Nat.cast_le.mpr (Nat.sub_le _ _)),
    fun e ↦ (hN e).trans (Nat.cast_le.mpr (Nat.sub_le _ _))⟩

theorem lampStep_mul_left {D : Set ℤ} (x : LampGroup D) :
    (x * lampStep D).left = x.left * pointLamp D x.right.toAdd := by
  change x.left * shiftAut D x.right.toAdd (pointLamp D 0) = _
  rw [shift_pointLamp, zero_add]

theorem lampStep_mul_right {D : Set ℤ} (x : LampGroup D) :
    (x * lampStep D).right = x.right := by simp [lampStep]

theorem positionStep_mul_left {D : Set ℤ} (x : LampGroup D) :
    (x * positionStep D).left = x.left := by simp [positionStep]

theorem positionStep_mul_right {D : Set ℤ} (x : LampGroup D) :
    (x * positionStep D).right.toAdd = x.right.toAdd + 1 := by rfl

end MO303786

end

/- GapSchedules.lean -/
section

open Filter

namespace MO303786

open scoped Classical

def baseScale (j : ℕ) : ℕ := 2^(100^j)

def denseScale (j : ℕ) : ℕ := (baseScale j)^7

theorem two_le_baseScale (j : ℕ) : 2 ≤ baseScale j := by
  exact (show 2^1 = 2 by decide) ▸ Nat.pow_le_pow_right (by decide : 0 < 2)
    (by positivity : 0 < 100^j)

theorem baseScale_strictMono : StrictMono baseScale := by
  intro i j h
  exact Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) h)

theorem baseScale_tendsto : Tendsto baseScale atTop atTop :=
  baseScale_strictMono.tendsto_atTop

theorem denseScale_mono : Monotone denseScale := by
  intro i j hij
  exact Nat.pow_le_pow_left (baseScale_strictMono.monotone hij) _

theorem two_le_denseScale (j : ℕ) : 2 ≤ denseScale j :=
  (two_le_baseScale j).trans (by
    have hb : 0 < baseScale j := lt_of_lt_of_le (by decide) (two_le_baseScale j)
    have hp : (baseScale j)^1 ≤ (baseScale j)^7 := Nat.pow_le_pow_right hb (by decide)
    simpa only [pow_one,denseScale] using hp)

theorem denseScale_succ (j : ℕ) : denseScale (j+1) = (denseScale j)^100 := by
  unfold denseScale baseScale
  rw [pow_succ (100 : ℕ) j]
  simp only [← pow_mul]
  congr 1
  omega

def denseGapSet : Set ℤ :=
  {d | ∃ j, (denseScale j : ℤ) ≤ d ∧ d < 2*(denseScale j : ℤ)}

def squareGapSet : Set ℤ :=
  {d | ∃ i : ℕ, 0 < i ∧ d = (i^2 : ℕ)}

theorem denseGap_low_bound (j : ℕ) (d : ℤ) (hd : d ∈ denseGapSet)
    (hlim : d ≤ 4*((denseScale j)^20 : ℕ)) : d ≤ 2*(denseScale j : ℤ) := by
  obtain ⟨k,hlo,hhi⟩ := hd
  by_cases hk : k ≤ j
  · have hscale : (denseScale k : ℤ) ≤ denseScale j := by
      exact_mod_cast denseScale_mono hk
    omega
  · have hscale : (denseScale j)^100 ≤ denseScale k := by
      rw [← denseScale_succ]
      exact denseScale_mono (by omega)
    have h2 := two_le_denseScale j
    have h4 : 4 ≤ (denseScale j)^2 := by simpa using (Nat.pow_le_pow_left h2 2)
    have hless : 4*(denseScale j)^20 < (denseScale j)^100 := by
      calc
        _ ≤ (denseScale j)^2*(denseScale j)^20 := Nat.mul_le_mul_right _ h4
        _ = (denseScale j)^22 := (pow_add _ _ _).symm
        _ < _ := Nat.pow_lt_pow_right (by omega) (by decide)
    have h : (4*((denseScale j)^20 : ℕ) : ℤ) < (denseScale k : ℤ) := by
      exact_mod_cast hless.trans_le hscale
    exact False.elim ((not_lt_of_ge (hlo.trans hlim)) h)

private def markEmbedding : ℕ × ℕ ↪ ℤ × ℤ where
  toFun p := ((p.1 : ℤ),(p.1 : ℤ)+(p.2 : ℤ))
  inj' := by
    intro a b h
    have h1 : (a.1 : ℤ) = (b.1 : ℤ) := congrArg Prod.fst h
    have h2 : (a.1 : ℤ)+(a.2 : ℤ) = (b.1 : ℤ)+(b.2 : ℤ) := congrArg Prod.snd h
    exact Prod.ext (by omega) (by omega)

noncomputable def markedPairs (R : ℕ) (gaps : Finset ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.range R).product gaps).map markEmbedding

theorem markedPairs_card (R : ℕ) (gaps : Finset ℕ) :
    (markedPairs R gaps).card = R*gaps.card := by
  simp [markedPairs]

theorem markedPairs_short {D : Set ℤ} {R : ℕ} {gaps : Finset ℕ}
    (hgaps : ∀ d ∈ gaps, 0 < d ∧ d ≤ 2*R ∧ (d : ℤ) ∈ D) :
    ∀ e ∈ markedPairs R gaps, Allowed D e ∧ 4*(e.1.natAbs+e.2.natAbs)+4 ≤ 16*R+4 := by
  intro e he
  obtain ⟨⟨i,d⟩, hp, rfl⟩ := Finset.mem_map.mp he
  obtain ⟨hi,hd⟩ := Finset.mem_product.mp hp
  obtain ⟨hdpos,hdmax,hdD⟩ := hgaps d hd
  have hiR := Finset.mem_range.mp hi
  have he : ((i : ℤ)+(d : ℤ))-(i : ℤ) = d := by omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · change (i : ℤ) < (i : ℤ)+(d : ℤ)
    omega
  · change (i : ℤ)+(d : ℤ)-(i : ℤ) ∈ D
    rw [he]
    exact hdD
  · change 4*((i : ℤ).natAbs+((i : ℤ)+(d : ℤ)).natAbs)+4 ≤ 16*R+4
    rw [← Int.natCast_add]
    simp only [Int.natAbs_natCast]
    omega

noncomputable def denseGaps (j : ℕ) : Finset ℕ :=
  Finset.Ico (denseScale j) (2*denseScale j)

theorem denseGaps_card (j : ℕ) : (denseGaps j).card = denseScale j := by
  rw [denseGaps,Nat.card_Ico]
  omega

theorem denseGaps_property (j : ℕ) (d : ℕ) (hd : d ∈ denseGaps j) :
    0 < d ∧ d ≤ 2*denseScale j ∧ (d : ℤ) ∈ denseGapSet := by
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hd
  refine ⟨by have := two_le_denseScale j; omega, hb.le, j, ?_, ?_⟩
  · exact_mod_cast ha
  · exact_mod_cast hb

private def squareEmbedding : ℕ ↪ ℕ where
  toFun n := n^2
  inj' := (show StrictMono (fun n : ℕ => n^2) from
    fun _ _ h => Nat.pow_lt_pow_left h (by decide)).injective

noncomputable def squareGaps (r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 r).map squareEmbedding

theorem squareGaps_card (r : ℕ) : (squareGaps r).card = r := by
  simp [squareGaps, Nat.card_Icc]

theorem squareGaps_property (r : ℕ) (d : ℕ) (hd : d ∈ squareGaps r) :
    0 < d ∧ d ≤ 2*r^2 ∧ (d : ℤ) ∈ squareGapSet := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hd
  obtain ⟨hi1,hir⟩ := Finset.mem_Icc.mp hi
  change 0 < i^2 ∧ i^2 ≤ 2*r^2 ∧ (↑(i^2) : ℤ) ∈ squareGapSet
  have hic : 0 < i := by omega
  exact ⟨by positivity, (Nat.pow_le_pow_left hir _).trans (by omega), i,hic,rfl⟩

end MO303786

end

/- GapBoxCounts.lean -/
section

namespace MO303786

open scoped Classical

private theorem coverInterval_card (R : ℕ) :
    (heatTentInterval R).card = 4*R+1 := by
  rw [heatTentInterval,Int.card_Icc]
  omega

private theorem boxPairs_card_from_gap_set (D : Set ℤ) (R : ℕ) (J : Finset ℤ)
    (hJ : ∀ e ∈ boxPairs D R, e.2-e.1 ∈ J) :
    (boxPairs D R).card ≤ (4*R+1)*J.card := by
  rw [← coverInterval_card, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun e : ℤ × ℤ => (e.1,e.2-e.1))
  · intro e he
    exact Finset.mem_product.mpr ⟨(mem_boxPairs.mp he).1,hJ e he⟩
  · intro e _ f _ hef
    change (e.1,e.2-e.1) = (f.1,f.2-f.1) at hef
    obtain ⟨h1,h2⟩ := Prod.mk.inj hef
    exact Prod.ext h1 (by omega)

theorem boxPairs_dense_low_card (j : ℕ) :
    let R := (denseScale j)^20
    (boxPairs denseGapSet R).card ≤ (4*R+1)*(2*denseScale j) := by
  dsimp only
  let H := denseScale j
  let J := Finset.Icc (1 : ℤ) (2*(H : ℤ))
  have hJcard : J.card = 2*H := by
    dsimp [J]
    rw [Int.card_Icc]
    omega
  rw [← hJcard]
  apply boxPairs_card_from_gap_set
  intro e he
  obtain ⟨h1,h2,hD⟩ := mem_boxPairs.mp he
  have h1lo := (Finset.mem_Icc.mp h1).1
  have h2hi := (Finset.mem_Icc.mp h2).2
  have hlim : e.2-e.1 ≤ 4*((denseScale j)^20 : ℕ) := by omega
  change e.2-e.1 ∈ J
  exact Finset.mem_Icc.mpr ⟨by have := hD.1; omega, denseGap_low_bound j _ hD.2 hlim⟩

private def natIntEmbedding : ℕ ↪ ℤ where
  toFun n := n
  inj' := by
    intro a b h
    change (a : ℤ) = (b : ℤ) at h
    exact_mod_cast h

theorem boxPairs_square_card (r : ℕ) :
    (boxPairs squareGapSet (r^2)).card ≤ (4*r^2+1)*(2*r) := by
  let J := (squareGaps (2*r)).map natIntEmbedding
  have hJcard : J.card = 2*r := by simp [J, squareGaps_card]
  rw [← hJcard]
  apply boxPairs_card_from_gap_set
  intro e he
  obtain ⟨h1,h2,hD⟩ := mem_boxPairs.mp he
  obtain ⟨i,hi,heq⟩ := hD.2
  have h1lo := (Finset.mem_Icc.mp h1).1
  have h2hi := (Finset.mem_Icc.mp h2).2
  have hlim : e.2-e.1 ≤ 4*((r^2 : ℕ) : ℤ) := by omega
  have hlimNat : i^2 ≤ (2*r)^2 := by
    have hlim' : i^2 ≤ 4*r^2 := by exact_mod_cast (heq ▸ hlim)
    norm_num [mul_pow] at *
    exact hlim'
  have hir : i ≤ 2*r := by
    by_contra! h
    exact (not_lt_of_ge hlimNat) (Nat.pow_lt_pow_left h (by decide))
  apply Finset.mem_map.mpr
  refine ⟨i^2, ?_, heq.symm⟩
  unfold squareGaps
  exact Finset.mem_map.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi,hir⟩,rfl⟩

end MO303786

end

/- GridEntropy.lean -/
section

namespace MO303786

open scoped Classical

private theorem entropy_lower_left {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    2 * p * Real.log 2 ≤ Real.binEntropy p := by
  have hx : (2 : ℝ)⁻¹ ∈ Set.Icc 0 1 := by norm_num
  have hy : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have ha : 0 ≤ 2 * p := by positivity
  have hb : 0 ≤ 1 - 2 * p := by linarith
  have hab : 2 * p + (1 - 2 * p) = 1 := by ring
  have h := Real.strictConcave_binEntropy.concaveOn.2 hx hy ha hb hab
  have hz : (2 * p) • ((2 : ℝ)⁻¹) + (1 - 2 * p) • (0 : ℝ) = p := by
    simp [smul_eq_mul]
    ring
  rw [hz] at h
  simpa [smul_eq_mul] using h

private theorem entropy_split_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    a * Real.log a + b * Real.log b + 2 * Real.log 2 * a ≤ (a + b) * Real.log (a + b) := by
  let s := a + b
  have hs : 0 < s := add_pos ha hb
  have h := entropy_lower_left (p := a / s) (div_nonneg ha.le hs.le) (by
    rw [div_le_iff₀ hs]
    dsimp [s]
    linarith)
  have hrem : 1 - a / s = b / s := by
    apply (eq_div_iff hs.ne').2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hs.ne']
    dsimp [s]
    ring
  rw [Real.binEntropy, hrem, Real.log_inv, Real.log_inv,
    Real.log_div ha.ne' hs.ne', Real.log_div hb.ne' hs.ne'] at h
  have hmult := mul_le_mul_of_nonneg_left h hs.le
  have ha' : s * (a / s) = a := by rw [mul_comm, div_mul_cancel₀ _ hs.ne']
  have hb' : s * (b / s) = b := by rw [mul_comm, div_mul_cancel₀ _ hs.ne']
  have hleft : s * (2 * (a / s) * Real.log 2) = 2 * Real.log 2 * a := by
    calc
      _ = 2 * Real.log 2 * (s * (a / s)) := by ring
      _ = _ := by rw [ha']
  have hright : s * (a / s * -(Real.log a - Real.log s) +
      b / s * -(Real.log b - Real.log s)) =
      s * Real.log s - (a * Real.log a + b * Real.log b) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, ha', hb']
    dsimp [s]
    ring
  rw [hleft, hright] at hmult
  linarith

private theorem entropy_split (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log a + b * Real.log b + 2 * Real.log 2 * min a b ≤ (a + b) * Real.log (a + b) := by
  rcases ha.eq_or_lt with h | ha'
  · simp [← h, min_eq_left hb]
  rcases hb.eq_or_lt with h | hb'
  · simp [← h, min_eq_right ha]
  rcases le_total a b with hab | hba
  · simpa [min_eq_left hab] using entropy_split_pos ha' hb' hab
  · simpa [min_eq_right hba, add_comm] using entropy_split_pos hb' ha' hba

/-- Oriented unit edges on an integer grid, preserving the row tag. -/
def GridStep {ι τ : Type*} (x y : τ × (ι → ℤ)) : Prop :=
  x.1 = y.1 ∧ ∃ i, y.2 i = x.2 i + 1 ∧ ∀ j, j ≠ i → y.2 j = x.2 j

/-- Each undirected unit edge is counted once, from its lower endpoint. -/
noncomputable def gridEdges {ι τ : Type*} (F : Finset (τ × (ι → ℤ))) :
    Finset ((τ × (ι → ℤ)) × (τ × (ι → ℤ))) :=
  (F ×ˢ F).filter (fun e ↦ GridStep e.1 e.2)

theorem mem_gridEdges {ι τ : Type*} {F : Finset (τ × (ι → ℤ))}
    {x y : τ × (ι → ℤ)} : (x, y) ∈ gridEdges F ↔ x ∈ F ∧ y ∈ F ∧ GridStep x y := by
  simp [gridEdges, and_assoc]

private theorem split_card {ι τ : Type*} (F : Finset (τ × (ι → ℤ))) (i : ι) (r : ℤ) :
    let L := F.filter (fun x ↦ x.2 i ≤ r)
    let R := F.filter (fun x ↦ r < x.2 i)
    (gridEdges F).card ≤ (gridEdges L).card + (gridEdges R).card + min L.card R.card := by
  let L := F.filter (fun x ↦ x.2 i ≤ r)
  let R := F.filter (fun x ↦ r < x.2 i)
  let C := (gridEdges F).filter (fun e ↦ e.1.2 i ≤ r ∧ r < e.2.2 i)
  have cross {e : (τ × (ι → ℤ)) × (τ × (ι → ℤ))} (he : e ∈ C) :
      e.1.1 = e.2.1 ∧ e.1.2 i = r ∧ e.2.2 i = r + 1 ∧
        ∀ j, j ≠ i → e.2.2 j = e.1.2 j := by
    have hC : e ∈ gridEdges F ∧ e.1.2 i ≤ r ∧ r < e.2.2 i := Finset.mem_filter.mp he
    obtain ⟨_, _, htag, j, hstep, hrest⟩ := mem_gridEdges.mp hC.1
    have hji : j = i := by
      by_contra hne
      have := hrest i (Ne.symm hne)
      omega
    subst j
    exact ⟨htag, by omega, by omega, hrest⟩
  have hL : C.card ≤ L.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro e he
      have hC : e ∈ gridEdges F ∧ e.1.2 i ≤ r ∧ r < e.2.2 i := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(mem_gridEdges.mp hC.1).1, hC.2.1⟩
    · intro e he f hf h
      obtain ⟨hetag, _, hei, herest⟩ := cross he
      obtain ⟨hftag, _, hfi, hfrest⟩ := cross hf
      refine Prod.ext h (Prod.ext ?_ (funext fun j ↦ ?_))
      · rw [← hetag, ← hftag, h]
      · by_cases hj : j = i
        · subst j
          exact hei.trans hfi.symm
        · rw [herest j hj, hfrest j hj, h]
  have hR : C.card ≤ R.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro e he
      have hC : e ∈ gridEdges F ∧ e.1.2 i ≤ r ∧ r < e.2.2 i := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(mem_gridEdges.mp hC.1).2.1, hC.2.2⟩
    · intro e he f hf h
      obtain ⟨hetag, hei, _, herest⟩ := cross he
      obtain ⟨hftag, hfi, _, hfrest⟩ := cross hf
      refine Prod.ext (Prod.ext ?_ (funext fun j ↦ ?_)) h
      · rw [hetag, hftag, h]
      · by_cases hj : j = i
        · subst j
          exact hei.trans hfi.symm
        · rw [← herest j hj, ← hfrest j hj, h]
  have hsub : gridEdges F ⊆ gridEdges L ∪ gridEdges R ∪ C := by
    rintro ⟨x, y⟩ he
    obtain ⟨hx, hy, hstep⟩ := mem_gridEdges.mp he
    have hmono : x.2 i ≤ y.2 i := by
      obtain ⟨_, j, hj, hrest⟩ := hstep
      by_cases hij : i = j
      · subst j
        omega
      · rw [hrest i hij]
    by_cases hl : y.2 i ≤ r
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_gridEdges.mpr
        ⟨Finset.mem_filter.mpr ⟨hx, hmono.trans hl⟩, Finset.mem_filter.mpr ⟨hy, hl⟩, hstep⟩))
    · by_cases hr : r < x.2 i
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_gridEdges.mpr
          ⟨Finset.mem_filter.mpr ⟨hx, hr⟩, Finset.mem_filter.mpr ⟨hy, hr.trans_le hmono⟩, hstep⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, le_of_not_gt hr, lt_of_not_ge hl⟩)
  change (gridEdges F).card ≤ (gridEdges L).card + (gridEdges R).card + min L.card R.card
  calc
    _ ≤ (gridEdges L ∪ gridEdges R ∪ C).card := Finset.card_le_card hsub
    _ ≤ (gridEdges L ∪ gridEdges R).card + C.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add (Finset.card_union_le _ _) (le_min hL hR)

/-- A finite set of n points in any tagged integer grid contains at most n log₂(n)/2 unit edges. -/
theorem gridEdges_card_log_bound {ι τ : Type*} (F : Finset (τ × (ι → ℤ))) :
    2 * Real.log 2 * ((gridEdges F).card : ℝ) ≤ (F.card : ℝ) * Real.log F.card := by
  classical
  induction F using Finset.strongInductionOn
  rename_i F ih
  by_cases hNonempty : (gridEdges F).Nonempty
  · obtain ⟨⟨x, y⟩, he⟩ := hNonempty
    obtain ⟨hx, hy, _, i, hstep, _⟩ := mem_gridEdges.mp he
    let r := x.2 i
    let L := F.filter (fun v ↦ v.2 i ≤ r)
    let R := F.filter (fun v ↦ r < v.2 i)
    have hL : L ⊂ F := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro h
      have hmem : y ∈ L := h ▸ hy
      have : y.2 i ≤ r := (Finset.mem_filter.mp hmem).2
      dsimp [r] at this
      omega
    have hR : R ⊂ F := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro h
      have hmem : x ∈ R := h ▸ hx
      have : r < x.2 i := (Finset.mem_filter.mp hmem).2
      dsimp [r] at this
      omega
    have hsplit : L.card + R.card = F.card := by
      simpa [L, R, not_le] using
        (Finset.card_filter_add_card_filter_not (s := F) (fun v : τ × (ι → ℤ) ↦ v.2 i ≤ r))
    have hsplitR : (L.card : ℝ) + R.card = F.card := by exact_mod_cast hsplit
    have hnat : (gridEdges F).card ≤
        (gridEdges L).card + (gridEdges R).card + min L.card R.card := split_card F i r
    have hedge : ((gridEdges F).card : ℝ) ≤
        ((gridEdges L).card : ℝ) + ((gridEdges R).card : ℝ) +
          min (L.card : ℝ) (R.card : ℝ) := by exact_mod_cast hnat
    have hscale := mul_le_mul_of_nonneg_left hedge
      (show 0 ≤ 2 * Real.log 2 from by positivity)
    have e := entropy_split L.card R.card (by positivity) (by positivity)
    rw [hsplitR] at e
    linarith [ih L hL, ih R hR]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hNonempty]
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

theorem gridEdges_card_log₂_bound {ι τ : Type*} (F : Finset (τ × (ι → ℤ))) :
    2 * ((gridEdges F).card : ℝ) ≤ (F.card : ℝ) * Real.log F.card / Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  simpa [mul_assoc, mul_comm, mul_left_comm] using gridEdges_card_log_bound F

/-- An average of at least m incident selected unit edges forces at least 2ᵐ vertices. -/
theorem pow_le_card_of_gridEdges {ι τ : Type*} (F : Finset (τ × (ι → ℤ))) (m : ℕ)
    (hF : F.Nonempty) (hm : m * F.card ≤ 2 * (gridEdges F).card) :
    2 ^ m ≤ F.card := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hreal : (m : ℝ) * F.card ≤ 2 * (gridEdges F).card := by exact_mod_cast hm
  have hlog := mul_le_mul_of_nonneg_left hreal h2.le
  have hbound : Real.log 2 * ((m : ℝ) * F.card) ≤ (F.card : ℝ) * Real.log F.card :=
    hlog.trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using gridEdges_card_log_bound F)
  have hcancel : Real.log 2 * (m : ℝ) ≤ Real.log F.card := by
    apply le_of_mul_le_mul_right _ hFpos
    simpa only [mul_assoc, mul_comm (Real.log F.card) (F.card : ℝ)] using hbound
  have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hpow : (2 : ℝ)^m ≤ F.card := by
    rw [← Real.log_le_log_iff hp hFpos, Real.log_pow, mul_comm]
    exact hcancel
  exact_mod_cast hpow

end MO303786

end

/- GridEnergy.lean -/
section

namespace MO303786

open scoped Classical BigOperators

/-- Add one unit in coordinate i. -/
noncomputable def gridShift {ι τ : Type*} (i : ι) (x : τ × (ι → ℤ)) :
    τ × (ι → ℤ) :=
  (x.1, fun j ↦ if j = i then x.2 j + 1 else x.2 j)

/-- Lower endpoints of unit edges in the i direction. -/
noncomputable def shiftOverlap {ι τ : Type*} (F : Finset (τ × (ι → ℤ))) (i : ι) :
    Finset (τ × (ι → ℤ)) :=
  F.filter (fun x ↦ gridShift i x ∈ F)

theorem gridStep_gridShift {ι τ : Type*} (i : ι) (x : τ × (ι → ℤ)) :
    GridStep x (gridShift i x) := by
  refine ⟨rfl, i, ?_, ?_⟩
  · simp [gridShift]
  · intro j hj
    simp [gridShift, hj]

theorem sum_shiftOverlap_card_le_gridEdges {ι τ : Type*}
    (F : Finset (τ × (ι → ℤ))) (I : Finset ι) :
    ∑ i ∈ I, (shiftOverlap F i).card ≤ (gridEdges F).card := by
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn (fun p ↦ (p.2, gridShift p.1 p.2))
  · intro p hp
    obtain ⟨_, hm⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hmem, hshift⟩ := Finset.mem_filter.mp hm
    exact mem_gridEdges.mpr ⟨hmem, hshift, gridStep_gridShift p.1 p.2⟩
  · rintro ⟨i, x⟩ _ ⟨j, y⟩ _ he
    obtain ⟨(rfl : x = y), h⟩ := Prod.mk.inj he
    have hij : i = j := by
      by_contra hn
      have hz := congrArg (fun v : τ × (ι → ℤ) ↦ v.2 i) h
      simp [gridShift, hn] at hz
    subst j
    rfl

/-- If at least half the vertices are lower endpoints in each selected direction, then the
number of vertices is exponential in the number of selected directions. -/
theorem pow_card_of_shiftOverlap {ι τ : Type*}
    (F : Finset (τ × (ι → ℤ))) (I : Finset ι) (hF : F.Nonempty)
    (h : ∀ i ∈ I, F.card ≤ 2 * (shiftOverlap F i).card) : 2 ^ I.card ≤ F.card := by
  apply pow_le_card_of_gridEdges F I.card hF
  calc
    I.card * F.card = ∑ _ ∈ I, F.card := by simp
    _ ≤ ∑ i ∈ I, 2 * (shiftOverlap F i).card := Finset.sum_le_sum h
    _ = 2 * ∑ i ∈ I, (shiftOverlap F i).card := by rw [Finset.mul_sum]
    _ ≤ 2 * (gridEdges F).card := Nat.mul_le_mul_left 2 (sum_shiftOverlap_card_le_gridEdges F I)

end MO303786

end

/- LampExpansion.lean -/
section

namespace MO303786

open scoped Classical

/-- Starting vertices whose right translate leaves a finite set. -/
noncomputable def escape {G : Type*} [Group G] (F : Finset G) (g : G) : Finset G :=
  F.filter (fun x => x*g ∉ F)

private theorem escape_product {G : Type*} [Group G] (F : Finset G) (g h : G) :
    (escape F (g*h)).card ≤ (escape F g).card + (escape F h).card := by
  let untranslate : G ↪ G := ⟨fun x => x*g⁻¹, fun a b he => mul_right_cancel he⟩
  calc
    _ ≤ (escape F g ∪ (escape F h).map untranslate).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxF,hout⟩ := Finset.mem_filter.mp hx
      by_cases hg : x*g ∈ F
      · apply Finset.mem_union_right
        apply Finset.mem_map.mpr
        refine ⟨x*g,Finset.mem_filter.mpr ⟨hg,?_⟩,?_⟩
        · simpa only [mul_assoc] using hout
        · change (x*g)*g⁻¹ = x
          simp
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxF,hg⟩)
    _ ≤ _ := by
      simpa only [Finset.card_map] using (Finset.card_union_le (escape F g) ((escape F h).map untranslate))

/-- For any generator word, the lost vertices are bounded by word length
times the largest loss under one generator. -/
theorem escape_word_card {G : Type*} [Group G] (F : Finset G)
    (generators : Finset G) (w : List G) (hw : ∀ g ∈ w, g ∈ generators)
    (bound : ℕ) (hbound : ∀ g ∈ generators, (escape F g).card ≤ bound) :
    (escape F w.prod).card ≤ w.length * bound := by
  induction w with
  | nil => simp [escape]
  | cons g w ih =>
    have hg := hbound g (hw g (List.mem_cons_self ..))
    have hTail : ∀ a ∈ w, a ∈ generators := fun a ha => hw a (List.mem_cons_of_mem _ ha)
    simpa only [List.prod_cons,List.length_cons,Nat.succ_mul, add_comm] using
      (escape_product F g w.prod).trans (Nat.add_le_add hg (ih hTail))

private noncomputable def gridEmbedding (D : Set ℤ) :
    LampGroup D ↪ (Multiplicative ℤ × LampCoordinates) × ((ℤ × ℤ) → ℤ) where
  toFun x := ((x.right,x.left.lamps),fun e => frameCentral x e)
  inj' := by
    intro x y he
    have htag := congrArg Prod.fst he
    have hright : x.right = y.right := congrArg Prod.fst htag
    have hlamps : x.left.lamps = y.left.lamps := congrArg Prod.snd htag
    have hcentral := congrArg Prod.snd he
    apply SemidirectProduct.ext _ hright
    apply LampState.ext hlamps
    ext e
    have hz := congrFun hcentral (e.1-x.right.toAdd,e.2-x.right.toAdd)
    dsimp only [frameCentral] at hz
    rw [← hright] at hz
    simpa only [shiftCentral_apply, sub_neg_eq_add, Prod.fst, Prod.snd,
      sub_add_cancel] using hz

private theorem gridEmbedding_apply_snd (D : Set ℤ) (x : LampGroup D) (e : ℤ × ℤ) :
    (gridEmbedding D x).2 e = frameCentral x e := rfl

private theorem grid_map_markAt (D : Set ℤ) (x : LampGroup D) (e : ℤ × ℤ) :
    gridEmbedding D (x*markAt D e) = gridShift e (gridEmbedding D x) := by
  apply Prod.ext
  · exact Prod.ext (markAt_keeps_position x e) (markAt_keeps_lamps x e)
  · funext p
    simp only [gridShift, gridEmbedding_apply_snd, frameCentral_markAt, Finsupp.add_apply]
    by_cases h : p=e
    · subst p
      simp
    · simp [h]

private theorem grid_shift_overlap (D : Set ℤ) (F : Finset (LampGroup D)) (e : ℤ×ℤ) :
    shiftOverlap (F.map (gridEmbedding D)) e =
      (F.filter (fun x => x*markAt D e ∈ F)).map (gridEmbedding D) := by
  ext y
  simp only [shiftOverlap, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,z,hz,heq⟩
    rw [← grid_map_markAt] at heq
    have hzEq : z = x*markAt D e := (gridEmbedding D).injective heq
    exact ⟨x, ⟨hx,hzEq ▸ hz⟩,rfl⟩
  · rintro ⟨x,⟨hx,hw⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,x*markAt D e,hw, grid_map_markAt D x e⟩

/-- A finite set containing at least half of each marked coordinate's outgoing
unit edges has at least 2 to the power of the number of marks vertices. -/
theorem card_ge_of_mark_overlap (D : Set ℤ) (F : Finset (LampGroup D))
    (I : Finset (ℤ × ℤ)) (hF : F.Nonempty)
    (h : ∀ e ∈ I, 2*(escape F (markAt D e)).card ≤ F.card) :
    2^I.card ≤ F.card := by
  have hmap : (F.map (gridEmbedding D)).Nonempty := Finset.Nonempty.map hF
  have hg := pow_card_of_shiftOverlap (F.map (gridEmbedding D)) I hmap
  rw [Finset.card_map] at hg
  apply hg
  intro e he
  rw [grid_shift_overlap, Finset.card_map]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := F) (p := fun x => x*markAt D e ∈ F)
  have hpart' : (F.filter (fun x => x*markAt D e ∈ F)).card +
      (escape F (markAt D e)).card = F.card := by
    convert hpart using 2 <;> apply congrArg Finset.card <;> ext x <;> simp only [escape, Finset.mem_filter]
  have hl := h e he
  omega

end MO303786

end

/- LampWords.lean -/
section

namespace MO303786

open scoped Classical

noncomputable def walkGenerators (D : Set ℤ) : Finset (LampGroup D) :=
  {positionStep D, (positionStep D)⁻¹, lampStep D, (lampStep D)⁻¹}

theorem mem_walkGenerators {D} {g : LampGroup D} :
    g ∈ walkGenerators D ↔ g = positionStep D ∨ g = (positionStep D)⁻¹ ∨
      g = lampStep D ∨ g = (lampStep D)⁻¹ := by
  simp [walkGenerators]

private theorem exists_shift_word (D : Set ℤ) (i : ℤ) :
    ∃ w : List (LampGroup D), w.prod = (positionStep D)^i ∧
      w.length = i.natAbs ∧ ∀ g ∈ w, g ∈ walkGenerators D := by
  cases i with
  | ofNat n =>
    refine ⟨List.replicate n (positionStep D),?_,by simp,?_⟩
    · simp
    · intro g hg
      exact mem_walkGenerators.mpr (Or.inl (List.eq_of_mem_replicate hg))
  | negSucc n =>
    refine ⟨List.replicate (n+1) ((positionStep D)⁻¹),?_,by simp,?_⟩
    · simp [zpow_negSucc, inv_pow]
    · intro g hg
      exact mem_walkGenerators.mpr (Or.inr (Or.inl (List.eq_of_mem_replicate hg)))

private theorem exists_lamp_word (D : Set ℤ) (i : ℤ) (g : LampGroup D)
    (hg : g ∈ walkGenerators D) :
    ∃ w : List (LampGroup D),
      w.prod = (positionStep D)^i * g * (positionStep D)^(-i) ∧
      w.length = 2*i.natAbs+1 ∧ ∀ a ∈ w, a ∈ walkGenerators D := by
  obtain ⟨u,hu,huLen,huMem⟩ := exists_shift_word D i
  obtain ⟨v,hv,hvLen,hvMem⟩ := exists_shift_word D (-i)
  refine ⟨u ++ [g] ++ v,?_,?_,?_⟩
  · simp [List.prod_append,hu,hv,mul_assoc]
  · simp only [List.length_append,List.length_singleton,huLen,hvLen,Int.natAbs_neg]
    omega
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx|rfl)|hx
    · exact huMem _ hx
    · exact hg
    · exact hvMem _ hx

theorem exists_mark_word (D : Set ℤ) (i j : ℤ) (h : Allowed D (i,j)) :
    ∃ w : List (LampGroup D), w.prod = markAt D (i,j) ∧
      w.length = 4*(i.natAbs+j.natAbs)+4 ∧ ∀ a ∈ w, a ∈ walkGenerators D := by
  have hL : lampStep D ∈ walkGenerators D := mem_walkGenerators.mpr (by tauto)
  have hLinv : (lampStep D)⁻¹ ∈ walkGenerators D := mem_walkGenerators.mpr (by tauto)
  obtain ⟨u,hu,hul,hum⟩ := exists_lamp_word D i _ hL
  obtain ⟨v,hv,hvl,hvm⟩ := exists_lamp_word D j _ hL
  obtain ⟨u',hu',hu'l,hu'm⟩ := exists_lamp_word D i _ hLinv
  obtain ⟨v',hv',hv'l,hv'm⟩ := exists_lamp_word D j _ hLinv
  have hinv (k : ℤ) :
      (positionStep D)^k * (lampStep D)⁻¹ * (positionStep D)^(-k) = (lampAt D k)⁻¹ := by
    rw [lampAt_conjugate]
    simp [mul_inv_rev, zpow_neg, mul_assoc]
  refine ⟨u ++ v ++ u' ++ v',?_,?_,?_⟩
  · simp only [List.prod_append,hu,hv,hu',hv',hinv, ← lampAt_conjugate]
    exact (markAt_eq_commutator D i j h).symm
  · simp only [List.length_append,hul,hvl,hu'l,hv'l]
    omega
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with ((hx|hx)|hx)|hx
    · exact hum _ hx
    · exact hvm _ hx
    · exact hu'm _ hx
    · exact hv'm _ hx

theorem exists_walk_escape (D : Set ℤ) (F : Finset (LampGroup D)) (I : Finset (ℤ×ℤ))
    (hF : F.Nonempty) (hSmall : F.card < 2^I.card)
    (L : ℕ) (hL : 0 < L)
    (hI : ∀ e ∈ I, Allowed D e ∧ 4*(e.1.natAbs+e.2.natAbs)+4 ≤ L) :
    ∃ g ∈ walkGenerators D, ((F.card : ℝ)/(2*L)) ≤ (escape F g).card := by
  by_contra! hnone
  have hgen (g : LampGroup D) (hg : g ∈ walkGenerators D) :
      (escape F g).card ≤ F.card / (2*L) := by
    have h := hnone g hg
    rw [lt_div_iff₀ (by positivity)] at h
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    exact_mod_cast h.le
  apply (not_le_of_gt hSmall)
  apply card_ge_of_mark_overlap D F I hF
  intro e he
  obtain ⟨w,hw,hwlen,hwmem⟩ := exists_mark_word D e.1 e.2 (hI e he).1
  have hb := escape_word_card F (walkGenerators D) w hwmem (F.card / (2*L)) hgen
  have hwLen : w.length ≤ L := hwlen.trans_le (hI e he).2
  have hesc : (escape F (markAt D e)).card ≤ L*(F.card/(2*L)) := by
    calc
      _ = (escape F w.prod).card := by rw [hw]
      _ ≤ w.length * (F.card / (2*L)) := hb
      _ ≤ L * (F.card / (2*L)) := Nat.mul_le_mul_right _ hwLen
  calc
    _ ≤ 2*(L*(F.card/(2*L))) := Nat.mul_le_mul_left _ hesc
    _ = (F.card/(2*L))*(2*L) := by ac_rfl
    _ ≤ F.card := Nat.div_mul_le_self _ _

end MO303786

end

/- HeatUpper.lean -/
section

open scoped BigOperators
open MeasureTheory Set

namespace MO303786

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Unnormalized edge energy for a symmetric transition matrix. -/
def heatEnergy (w : ι → ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * (f i - f j) ^ 2

/-- The weight of directed edges leaving a set. -/
def heatExit (w : ι → ι → ℝ) (s : Finset ι) : ℝ := by
  classical
  exact ∑ i ∈ s, ∑ j ∈ Finset.univ \ s, w i j

private def heatStep (a b c : ℝ) (x : ℝ) : ℝ :=
  (Ico a b).indicator (fun _ => c) x

private lemma heatStep_integrable (a b c : ℝ) : Integrable (heatStep a b c) :=
  (integrableOn_const (μ := volume) (s := Ico a b) (C := c)
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ico

private lemma heatStep_integral (a b c : ℝ) :
    (∫ x : ℝ, heatStep a b c x) = max (b - a) 0 * c := by
  change (∫ x : ℝ, (Ico a b).indicator (fun _ => c) x) = _
  rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico, smul_eq_mul]

set_option maxHeartbeats 600000 in
private lemma heat_coarea {w : ι → ι → ℝ} {g : ι → ℝ} {V : ℕ} {h : ℝ}
    (hgn : ∀ i, 0 ≤ g i)
    (hsupp : (Finset.univ.filter (fun i => 0 < g i)).card ≤ V)
    (hcut : ∀ s : Finset ι, s ⊆ Finset.univ.filter (fun i => 0 < g i) →
      s.card ≤ V → h * s.card ≤ heatExit w s) :
    h * (∑ i, g i) ≤ ∑ i, ∑ j, max (g i - g j) 0 * w i j := by
  classical
  let left := fun x : ℝ => ∑ i, heatStep 0 (g i) h x
  let right := fun x : ℝ => ∑ i, ∑ j, heatStep (g j) (g i) (w i j) x
  have hleft : Integrable left := integrable_finsetSum _ fun i _ => heatStep_integrable 0 (g i) h
  have hright : Integrable right := integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => heatStep_integrable (g j) (g i) (w i j)
  have hpoint (x : ℝ) : left x ≤ right x := by
    by_cases hx : 0 ≤ x
    · let s : Finset ι := Finset.univ.filter (fun i => x < g i)
      have hsub : s ⊆ Finset.univ.filter (fun i => 0 < g i) := by
        intro i hi
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hx.trans_lt hi
      have hs : s.card ≤ V := (Finset.card_le_card hsub).trans hsupp
      have hl : left x = h * s.card := by
        simp only [left, heatStep, indicator, mem_Ico, hx, true_and, s]
        rw [←Finset.sum_filter]
        simp [mul_comm h]
      have hr : right x = heatExit w s := by
        simp only [right, heatStep, indicator, mem_Ico, heatExit]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hix : x < g i
        · simp only [hix, and_true, if_true]
          have hf : Finset.univ \ s = Finset.univ.filter (fun j => g j ≤ x) := by
            ext j
            simp [s, not_lt]
          rw [hf, Finset.sum_filter]
        · simp [hix]
      exact hl ▸ hr ▸ hcut s hsub hs
    · have hab : ∀ a : ℝ, 0 ≤ a → ¬ a ≤ x := fun a ha hax => hx (ha.trans hax)
      simp [left, right, heatStep, indicator, hab 0 le_rfl, hab _ (hgn _)]
  have hmain := integral_mono hleft hright hpoint
  have hl : (∫ x : ℝ, left x) = h * (∑ i, g i) := by
    unfold left
    rw [integral_finsetSum _ (fun i _ => heatStep_integrable 0 (g i) h)]
    simp_rw [heatStep_integral, sub_zero, max_eq_left (hgn _), mul_comm _ h, Finset.mul_sum]
  have hr : (∫ x : ℝ, right x) = ∑ i, ∑ j, max (g i - g j) 0 * w i j := by
    unfold right
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      heatStep_integrable (g j) (g i) (w i j))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum _ (fun j _ => heatStep_integrable (g j) (g i) (w i j))]
    simp_rw [heatStep_integral]
  rwa [hl, hr] at hmain

set_option maxHeartbeats 600000 in
/-- Local expansion controls the energy of functions supported on at most `V` vertices. -/
theorem heat_energy_ge {w : ι → ι → ℝ} {f : ι → ℝ} {V : ℕ} {h : ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hsym : ∀ i j, w i j = w j i)
    (hrow : ∀ i, ∑ j, w i j ≤ 1) (hh : 0 ≤ h) (hf : ∀ i, 0 ≤ f i)
    (hsupp : (Finset.univ.filter (fun i => 0 < f i)).card ≤ V)
    (hcut : ∀ s : Finset ι, s ⊆ Finset.univ.filter (fun i => 0 < f i) →
      s.card ≤ V → h * s.card ≤ heatExit w s) :
    h ^ 2 * (∑ i, f i ^ 2) / 4 ≤ heatEnergy w f := by
  classical
  let q := ∑ i, f i ^ 2
  let B := ∑ i, ∑ j, w i j * max (f i ^ 2 - f j ^ 2) 0
  let C := ∑ i, ∑ j, w i j * (f i + f j) ^ 2
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => sq_nonneg (f i)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw i j) (le_max_right _ _)
  have hE : 0 ≤ heatEnergy w f := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw i j) (sq_nonneg _)
  have hsupp_eq : (Finset.univ.filter (fun i => 0 < f i ^ 2)) =
      (Finset.univ.filter (fun i => 0 < f i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hp
      exact lt_of_le_of_ne (hf i) (by intro he; simp [← he] at hp)
    · intro hp
      positivity
  have hfirst : h * q ≤ B := by
    simpa only [q, B, mul_comm (max _ _)] using
      (heat_coarea (w := w) (g := fun i => f i ^ 2) (h := h) (V := V)
        (fun i => sq_nonneg _) (hsupp_eq.symm ▸ hsupp) (by simpa only [hsupp_eq] using hcut))
  have hC : C ≤ 4 * q := by
    have hcol (j : ι) : ∑ i, w i j ≤ 1 := by simpa only [hsym _ j] using hrow j
    calc
      C ≤ ∑ i, ∑ j, w i j * (2 * f i ^ 2 + 2 * f j ^ 2) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f i - f j)]) (hw i j)
      _ = (∑ i, (∑ j, w i j) * (2 * f i ^ 2)) + ∑ j, (∑ i, w i j) * (2 * f j ^ 2) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun i j => w i j * (2 * f j ^ 2))]
        simp_rw [Finset.sum_mul]
      _ ≤ (∑ i, 1 * (2 * f i ^ 2)) + ∑ j, 1 * (2 * f j ^ 2) := by
        exact add_le_add
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (by positivity))
          (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (by positivity))
      _ = 4 * q := by simp only [one_mul, ← Finset.mul_sum, q]; ring
  have hCS : B ^ 2 ≤ heatEnergy w f * C := by
    have hh' := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      ((Finset.univ : Finset ι).product (Finset.univ : Finset ι))
      (f := fun ij => w ij.1 ij.2 * (f ij.1 - f ij.2) ^ 2)
      (g := fun ij => w ij.1 ij.2 * (f ij.1 + f ij.2) ^ 2)
      (r := fun ij => w ij.1 ij.2 * max (f ij.1 ^ 2 - f ij.2 ^ 2) 0)
      (fun ij _ => mul_nonneg (hw _ _) (sq_nonneg _))
      (fun ij _ => mul_nonneg (hw _ _) (sq_nonneg _)) (by
        rintro ⟨i,j⟩ hij
        dsimp
        by_cases hz' : 0 ≤ f i ^ 2 - f j ^ 2
        · rw [max_eq_left hz']
          exact le_of_eq (by ring)
        · rw [max_eq_right (le_of_not_ge hz')]
          simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0)] using
            mul_nonneg (mul_nonneg (hw i j) (sq_nonneg (f i - f j)))
              (mul_nonneg (hw i j) (sq_nonneg (f i + f j))))
    have hsum (F : ι × ι → ℝ) :
        (∑ ij ∈ (Finset.univ : Finset ι).product (Finset.univ : Finset ι), F ij) =
          ∑ i, ∑ j, F (i, j) := Finset.sum_product _ _ _
    simp only [hsum] at hh'
    exact hh'
  have hsq : (h * q) ^ 2 ≤ heatEnergy w f * (4 * q) :=
    (pow_le_pow_left₀ (mul_nonneg hh hq) hfirst _).trans
      (hCS.trans (mul_le_mul_of_nonneg_left hC hE))
  rcases hq.eq_or_lt' with hz | hp
  · change h ^ 2 * q / 4 ≤ heatEnergy w f
    rw [hz, mul_zero, zero_div]
    exact hE
  · change h ^ 2 * q / 4 ≤ heatEnergy w f
    apply le_of_mul_le_mul_right _ (show 0 < 4 * q by positivity)
    linear_combination hsq

set_option maxHeartbeats 600000 in
/-- A nonnegative vector of mass at most one and squared norm at least `4 / V`
has a sufficiently large truncation supported on at most `V` vertices. -/
theorem heat_energy_ge_of_mass {w : ι → ι → ℝ} {f : ι → ℝ} {V : ℕ} {h : ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hsym : ∀ i j, w i j = w j i)
    (hrow : ∀ i, ∑ j, w i j ≤ 1) (hh : 0 ≤ h) (hf : ∀ i, 0 ≤ f i)
    (hmass : ∑ i, f i ≤ 1) (hsize : 4 ≤ (V : ℝ) * (∑ i, f i ^ 2))
    (hcut : ∀ s : Finset ι, s ⊆ Finset.univ.filter (fun i => 0 < f i) →
      s.card ≤ V → h * s.card ≤ heatExit w s) :
    h ^ 2 * (∑ i, f i ^ 2) / 16 ≤ heatEnergy w f := by
  classical
  let v := ∑ i, f i ^ 2
  let θ := v / 4
  let u := fun i => max (f i - θ) 0
  have hv : 0 < v := by
    by_contra! h
    have hz := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) V) h
    change 4 ≤ (V : ℝ) * v at hsize
    linarith
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let s : Finset ι := Finset.univ.filter fun i => 0 < u i
  have hs : s.card ≤ V := by
    have hsum : (s.card : ℝ) * θ ≤ ∑ i ∈ s, f i := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro i hi
      simp only [s, u, Finset.mem_filter, Finset.mem_univ, true_and, lt_max_iff,
        lt_irrefl, or_false, sub_pos] at hi
      exact hi.le
    have hmass' : (∑ i ∈ s, f i) ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun i _ _ => hf i)).trans hmass
    by_contra! hl
    have hl' : (V : ℝ) < s.card := by exact_mod_cast hl
    have hV : 1 ≤ (V : ℝ) * θ := by
      dsimp [θ]
      change 4 ≤ (V : ℝ) * v at hsize
      linarith
    exact (not_lt_of_ge (hsum.trans hmass')) (hV.trans_lt (mul_lt_mul_of_pos_right hl' hθ))
  have hq : v / 4 ≤ ∑ i, u i ^ 2 := by
    have hterm (i : ι) : f i ^ 2 ≤ 2 * u i ^ 2 + 2 * θ * f i := by
      let z := min (f i) θ
      have hzn : 0 ≤ z := le_min (hf i) hθ.le
      have hzi : z ≤ f i := min_le_left _ _
      have hzθ : z ≤ θ := min_le_right _ _
      have hzsq : z ^ 2 ≤ θ * f i := by
        rw [pow_two]
        exact (mul_le_mul_of_nonneg_left hzi hzn).trans (mul_le_mul_of_nonneg_right hzθ (hf i))
      have hdecomp : f i = u i + z := by
        rcases le_total θ (f i) with hi | hi
        · simp [u, z, max_eq_left (sub_nonneg.mpr hi), min_eq_right hi]
        · simp [u, z, max_eq_right (sub_nonpos.mpr hi), min_eq_left hi]
      have hh' : f i ^ 2 ≤ 2 * u i ^ 2 + 2 * z ^ 2 := by
        conv_lhs => rw [hdecomp]
        nlinarith [sq_nonneg (u i - z)]
      linarith
    have ht := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hterm i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at ht
    change v ≤ 2 * (∑ i, u i ^ 2) + 2 * θ * (∑ i, f i) at ht
    have hc : 2 * θ * (∑ i, f i) ≤ 2 * θ * 1 :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    dsimp only [θ] at ht hc
    linarith
  have hmono : heatEnergy w u ≤ heatEnergy w f := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (hw i j)
    have hdiff : |u i - u j| ≤ |f i - f j| := by
      have heq : f i - θ - (f j - θ) = f i - f j := by ring
      simpa only [u, heq] using abs_max_sub_max_le_abs (f i - θ) (f j - θ) 0
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hle : s ⊆ Finset.univ.filter (fun i => 0 < f i) := by
    intro i hi
    simp only [s, u, Finset.mem_filter, Finset.mem_univ, true_and, lt_max_iff,
      lt_irrefl, or_false, sub_pos] at hi ⊢
    exact hθ.trans hi
  have htr := heat_energy_ge hw hsym hrow hh (fun i => le_max_right _ _) hs
    (fun t hts ht => hcut t (hts.trans hle) ht)
  calc
    h ^ 2 * (∑ i, f i ^ 2) / 16 = h ^ 2 * (v / 4) / 4 := by ring
    _ ≤ h ^ 2 * (∑ i, u i ^ 2) / 4 := by gcongr
    _ ≤ heatEnergy w u := htr
    _ ≤ heatEnergy w f := hmono

/-- A sequence with geometric decay above a fixed threshold is bounded by the
larger of that threshold and the corresponding exponential curve. -/
theorem heat_decay {a : ℕ → ℝ} {κ t : ℝ} (hzero : a 0 ≤ 1)
    (ha : ∀ n, 0 ≤ a n) (hm : Antitone a)
    (hs : ∀ n, t < a n → a (n + 1) ≤ (1 - κ) * a n) :
    ∀ n, a n ≤ max t (Real.exp (-κ * n)) := by
  intro n
  induction n with
  | zero => simpa using hzero.trans (le_max_right t 1)
  | succ n ih =>
    by_cases ht : t < a n
    · have he : a n ≤ Real.exp (-κ * n) := by
        by_contra! hh
        exact (not_lt_of_ge ih) (max_lt ht hh)
      calc
        a (n + 1) ≤ (1 - κ) * a n := hs n ht
        _ ≤ Real.exp (-κ) * a n :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-κ)]) (ha n)
        _ ≤ Real.exp (-κ) * Real.exp (-κ * n) :=
          mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)
        _ = Real.exp (-κ * (n + 1 : ℕ)) := by rw [← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ _ := le_max_right _ _
    · exact (hm (Nat.le_succ n)).trans ((le_of_not_gt ht).trans (le_max_left _ _))

/-- Averaging against a finite transition matrix. -/
def heatStepVector (w : ι → ι → ℝ) (f : ι → ℝ) (i : ι) : ℝ := ∑ j, w i j * f j

set_option maxHeartbeats 800000 in
/-- A lazy symmetric substochastic step dissipates at least half the
unnormalized edge energy, even on a finite region where mass may exit. -/
theorem heat_step_sq_le {w : ι → ι → ℝ} (f : ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hsym : ∀ i j, w i j = w j i)
    (hrow : ∀ i, ∑ j, w i j ≤ 1) (hlazy : ∀ i, 1/2 ≤ w i i) :
    (∑ i, heatStepVector w f i ^ 2) ≤ (∑ i, f i ^ 2) - heatEnergy w f / 2 := by
  classical
  let q := fun i j => 2 * w i j - (if i = j then 1 else 0)
  let Q := heatStepVector q f
  let W := heatStepVector w f
  have hq : ∀ i j, 0 ≤ q i j := by
    intro i j
    by_cases h : i = j
    · subst j
      dsimp [q]
      rw [if_pos rfl]
      linarith [hlazy i]
    · simp [q, h, hw i j]
  have hqsym (i j : ι) : q i j = q j i := by simp [q, hsym i j, eq_comm]
  have hqrow (i : ι) : ∑ j, q i j ≤ 1 := by
    dsimp [q]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    linarith [hrow i]
  have hqcol (j : ι) : ∑ i, q i j ≤ 1 := by simpa only [hqsym _ j] using hqrow j
  have hvec (i : ι) : W i = (f i + Q i) / 2 := by
    simp only [W, Q, heatStepVector, q, sub_mul, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have hQ : (∑ i, Q i ^ 2) ≤ ∑ i, f i ^ 2 := by
    have hqi (i : ι) : Q i ^ 2 ≤ ∑ j, q i j * f j ^ 2 := by
      have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset ι)
        (r := fun j => q i j * f j) (f := fun j => q i j) (g := fun j => q i j * f j ^ 2)
        (fun j _ => hq i j) (fun j _ => mul_nonneg (hq i j) (sq_nonneg _))
        (fun j _ => le_of_eq (by ring))
      exact hcs.trans ((mul_le_mul_of_nonneg_right (hqrow i)
        (Finset.sum_nonneg fun j _ => mul_nonneg (hq i j) (sq_nonneg _))).trans_eq (one_mul _))
    calc
      (∑ i, Q i ^ 2) ≤ ∑ i, ∑ j, q i j * f j ^ 2 := Finset.sum_le_sum fun i _ => hqi i
      _ = ∑ j, (∑ i, q i j) * f j ^ 2 := by simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      _ ≤ ∑ j, 1 * f j ^ 2 := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hqcol j) (sq_nonneg _)
      _ = ∑ j, f j ^ 2 := by simp
  have hW : (∑ i, W i ^ 2) ≤ ∑ i, f i * W i := by
    have he : (∑ i, f i * W i) - (∑ i, W i ^ 2) =
        ((∑ i, f i ^ 2) - (∑ i, Q i ^ 2)) / 4 := by
      simp only [← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hvec]
      ring
    linarith
  have hE : heatEnergy w f ≤ 2 * ((∑ i, f i ^ 2) - (∑ i, f i * W i)) := by
    have hid : heatEnergy w f =
        2 * ((∑ i, (∑ j, w i j) * f i ^ 2) - (∑ i, f i * W i)) := by
      unfold heatEnergy
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul, W, heatStepVector]
      have he : ∀ i j, w i j * (f i - f j) ^ 2 =
          w i j * f i ^ 2 + w i j * f j ^ 2 - 2 * (f i * (w i j * f j)) := by
        intro i j
        ring
      simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hswap : (∑ i, ∑ j, w i j * f j ^ 2) = ∑ i, ∑ j, w i j * f i ^ 2 := by
        rw [Finset.sum_comm]
        simp only [hsym _ _]
      rw [hswap]
      ring
    rw [hid]
    have hnorm : (∑ i, (∑ j, w i j) * f i ^ 2) ≤ ∑ i, f i ^ 2 := by
      calc
        _ ≤ ∑ i, 1 * f i ^ 2 := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
        _ = _ := by simp
    linarith
  linarith

/-- One step contracts above the localized volume threshold. -/
theorem heat_step_decay {w : ι → ι → ℝ} {f : ι → ℝ} {V : ℕ} {h : ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hsym : ∀ i j, w i j = w j i)
    (hrow : ∀ i, ∑ j, w i j ≤ 1) (hlazy : ∀ i, 1/2 ≤ w i i) (hh : 0 ≤ h)
    (hf : ∀ i, 0 ≤ f i) (hmass : ∑ i, f i ≤ 1) (hsize : 4 ≤ (V : ℝ) * (∑ i, f i ^ 2))
    (hcut : ∀ s : Finset ι, s ⊆ Finset.univ.filter (fun i => 0 < f i) →
      s.card ≤ V → h * s.card ≤ heatExit w s) :
    (∑ i, heatStepVector w f i ^ 2) ≤ (1 - h ^ 2 / 32) * (∑ i, f i ^ 2) := by
  have hE := heat_energy_ge_of_mass hw hsym hrow hh hf hmass hsize hcut
  have hstep := heat_step_sq_le f hw hsym hrow hlazy
  linarith

end

end MO303786

end

/- GroupHeatUpper.lean -/
section

namespace MO303786

open MonoidAlgebra
open scoped BigOperators Classical

noncomputable section

variable {G : Type*} [Group G]

abbrev RealGroupAlgebra (G : Type*) [Group G] := MonoidAlgebra ℝ G

def walkHeatMass (p : RealGroupAlgebra G) : ℝ := p.coeff.sum (fun _ a => a)

def walkHeatNormSq (p : RealGroupAlgebra G) : ℝ := p.coeff.sum (fun _ a => a ^ 2)

def walkHeatExit (p : RealGroupAlgebra G) (F : Finset G) : ℝ := by
  classical
  exact ∑ x ∈ F, ∑ g ∈ p.coeff.support, if x * g ∈ F then 0 else p.coeff g

private lemma collect_walk_row (p : RealGroupAlgebra G) (U : Finset G) (x : G) :
    (∑ y ∈ U, p.coeff (x⁻¹ * y)) =
      ∑ g ∈ p.coeff.support, if x * g ∈ U then p.coeff g else 0 := by
  classical
  let e : G ↪ G := mulLeftEmbedding x⁻¹
  let T := p.coeff.support.filter (fun g => x * g ∈ U)
  have hT : T ⊆ U.map e := by
    intro g hg
    have hmg := (Finset.mem_filter.mp hg).2
    exact Finset.mem_map.mpr ⟨x * g, hmg, by change x⁻¹ * (x * g) = g; simp⟩
  calc
    _ = ∑ g ∈ U.map e, p.coeff g := (Finset.sum_map U e p.coeff).symm
    _ = ∑ g ∈ T, p.coeff g := (Finset.sum_subset hT (by
      intro g hg hnot
      by_contra hn
      obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hg
      change x⁻¹ * y = g at he
      have key : x * g = y := by rw [← he]; simp
      exact hnot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hn, by rwa [key]⟩))).symm
    _ = _ := Finset.sum_filter _ _

theorem walkHeatExit_eq_row_deficit (p : RealGroupAlgebra G) (F : Finset G) :
    walkHeatExit p F = ∑ x ∈ F, (walkHeatMass p - ∑ y ∈ F, p.coeff (x⁻¹ * y)) := by
  classical
  apply Finset.sum_congr rfl
  intro x hx
  rw [collect_walk_row, walkHeatMass, Finsupp.sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  split_ifs <;> simp

private def walkRegion (p f : RealGroupAlgebra G) : Finset G := by
  classical
  exact f.coeff.support.biUnion (fun x => p.coeff.support.map (mulLeftEmbedding x))

private lemma walkRegion_mul_mem {p f : RealGroupAlgebra G} {x g : G}
    (hx : x ∈ f.coeff.support) (hg : g ∈ p.coeff.support) : x * g ∈ walkRegion p f := by
  classical
  exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_map.mpr ⟨g, hg, rfl⟩⟩

private lemma walkRegion_support_subset {p f : RealGroupAlgebra G} (h1 : 1/2 ≤ p.coeff 1) :
    f.coeff.support ⊆ walkRegion p f := by
  intro x hx
  have hp : 1 ∈ p.coeff.support := Finsupp.mem_support_iff.mpr (by linarith)
  simpa using walkRegion_mul_mem hx hp

private lemma walkRegion_convoluted_subset (p f : RealGroupAlgebra G) :
    (f * p).coeff.support ⊆ walkRegion p f := by
  classical
  intro x hx
  by_contra hnot
  apply (Finsupp.mem_support_iff.mp hx)
  rw [coeff_mul_apply_left, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro a ha
  have hz : p.coeff (a⁻¹ * x) = 0 := by
    by_contra hp
    have hh := walkRegion_mul_mem ha (Finsupp.mem_support_iff.mpr hp)
    exact hnot (by simpa using hh)
  rw [hz, mul_zero]

private def regionWeights (p f : RealGroupAlgebra G) (x y : walkRegion p f) : ℝ :=
  p.coeff ((x : G)⁻¹ * (y : G))

private lemma regionWeights_symm {p f : RealGroupAlgebra G}
    (hsym : ∀ x, p.coeff x⁻¹ = p.coeff x) (x y : walkRegion p f) :
    regionWeights p f x y = regionWeights p f y x := by
  simpa [regionWeights] using (hsym ((x : G)⁻¹ * (y : G))).symm

private lemma regionWeights_row {p f : RealGroupAlgebra G} (hp : ∀ x, 0 ≤ p.coeff x)
    (hmass : walkHeatMass p = 1) (x : walkRegion p f) : ∑ y, regionWeights p f x y ≤ 1 := by
  classical
  simp only [regionWeights]
  rw [Finset.sum_coe_sort (walkRegion p f) (fun y => p.coeff ((x : G)⁻¹ * y)),
    collect_walk_row, ← hmass, walkHeatMass, Finsupp.sum]
  exact Finset.sum_le_sum fun y _ => by split_ifs <;> simp [hp]

private lemma region_exit_eq {p f : RealGroupAlgebra G} (s : Finset (walkRegion p f))
    (hs : ∀ x ∈ s, (x : G) ∈ f.coeff.support) :
    heatExit (regionWeights p f) s = walkHeatExit p (s.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  let : DecidableEq (walkRegion p f) := fun a b => Classical.propDecidable (a = b)
  let e : walkRegion p f ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  let S := s.map e
  have hS : S ⊆ walkRegion p f := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  rw [walkHeatExit_eq_row_deficit]
  unfold heatExit
  change (∑ x ∈ s, ∑ y ∈ Finset.univ \ s, regionWeights p f x y) =
    ∑ x ∈ S, (walkHeatMass p - ∑ y ∈ S, p.coeff (x⁻¹ * y))
  rw [show S = s.map e by rfl, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x hx
  have hU : (Finset.univ \ s).map e = walkRegion p f \ S := by
    ext y
    simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.property, fun h => hv (by
        obtain ⟨w, hw, he⟩ := Finset.mem_map.mp h
        exact (e.injective he) ▸ hw)⟩
    · rintro ⟨hy, hny⟩
      exact ⟨⟨y, hy⟩, fun hy' => hny (Finset.mem_map.mpr ⟨⟨y, hy⟩, hy', rfl⟩), rfl⟩
  have hrow : (∑ y ∈ walkRegion p f, p.coeff ((x : G)⁻¹ * y)) = walkHeatMass p := by
    rw [collect_walk_row, walkHeatMass, Finsupp.sum]
    apply Finset.sum_congr rfl
    intro g hg
    rw [if_pos (walkRegion_mul_mem (hs x hx) hg)]
  have hmap (T : Finset (walkRegion p f)) :
      (∑ y ∈ T, regionWeights p f x y) = ∑ y ∈ T.map e, p.coeff ((x : G)⁻¹ * y) :=
    (Finset.sum_map T e (fun y => p.coeff ((x : G)⁻¹ * y))).symm
  rw [hmap, hU, Finset.sum_sdiff_eq_sub hS, hrow]
  rfl

private lemma walk_sum_region {p f : RealGroupAlgebra G}
    (hs : f.coeff.support ⊆ walkRegion p f) (φ : ℝ → ℝ) (hφ : φ 0 = 0) :
    (∑ x : walkRegion p f, φ (f.coeff x)) = f.coeff.sum (fun _ a => φ a) := by
  classical
  rw [Finset.sum_coe_sort (walkRegion p f) (fun x => φ (f.coeff x)), Finsupp.sum]
  symm
  apply Finset.sum_subset hs
  intro x _ hx
  rw [Finsupp.notMem_support_iff.mp hx, hφ]

private lemma walk_step_region {p f : RealGroupAlgebra G} (hlazy : 1/2 ≤ p.coeff 1)
    (hsym : ∀ z, p.coeff z⁻¹ = p.coeff z) (x : walkRegion p f) :
    heatStepVector (regionWeights p f) (fun y => f.coeff y) x = (f * p).coeff x := by
  classical
  simp only [heatStepVector, regionWeights]
  rw [Finset.sum_coe_sort (walkRegion p f) (fun y => p.coeff ((x : G)⁻¹ * y) * f.coeff y),
    coeff_mul_apply_left, Finsupp.sum]
  calc
    _ = ∑ y ∈ f.coeff.support, p.coeff ((x : G)⁻¹ * y) * f.coeff y :=
      (Finset.sum_subset (walkRegion_support_subset hlazy) (by
        intro y _ hy
        rw [Finsupp.notMem_support_iff.mp hy, mul_zero])).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      rw [show y⁻¹ * (x : G) = ((x : G)⁻¹ * y)⁻¹ by simp, hsym, mul_comm]

private lemma walk_norm_step_region {p f : RealGroupAlgebra G} (hlazy : 1/2 ≤ p.coeff 1)
    (hsym : ∀ z, p.coeff z⁻¹ = p.coeff z) :
    (∑ x : walkRegion p f, (heatStepVector (regionWeights p f) (fun y => f.coeff y) x) ^ 2) =
      walkHeatNormSq (f * p) := by
  classical
  simp only [walk_step_region hlazy hsym, walkHeatNormSq]
  rw [Finset.sum_coe_sort (walkRegion p f) (fun y => (f * p).coeff y ^ 2), Finsupp.sum]
  symm
  apply Finset.sum_subset (walkRegion_convoluted_subset p f)
  intro x _ hx
  rw [Finsupp.notMem_support_iff.mp hx]
  norm_num

/-- The squared mass of a finite convolution vector cannot increase under a
lazy symmetric probability walk. Above the volume threshold, a uniform small-cut
expansion assumption gives the stronger contraction. -/
theorem group_heat_step {p f : RealGroupAlgebra G} (hp : ∀ z, 0 ≤ p.coeff z)
    (hsym : ∀ z, p.coeff z⁻¹ = p.coeff z) (hlazy : 1/2 ≤ p.coeff 1)
    (hpmass : walkHeatMass p = 1) (hf : ∀ z, 0 ≤ f.coeff z)
    (hfmass : walkHeatMass f ≤ 1) {V : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (hcut : ∀ S : Finset G, S.card ≤ V → h * S.card ≤ walkHeatExit p S) :
    walkHeatNormSq (f * p) ≤ walkHeatNormSq f ∧
      (4 ≤ (V : ℝ) * walkHeatNormSq f →
        walkHeatNormSq (f * p) ≤ (1 - h ^ 2 / 32) * walkHeatNormSq f) := by
  classical
  let w := regionWeights p f
  let v := fun x : walkRegion p f => f.coeff x
  have hw (i j : walkRegion p f) : 0 ≤ w i j := hp _
  have hws (i j : walkRegion p f) : w i j = w j i := regionWeights_symm hsym i j
  have hwr (i : walkRegion p f) : ∑ j, w i j ≤ 1 := regionWeights_row hp hpmass i
  have hwl (i : walkRegion p f) : 1/2 ≤ w i i := by simpa [w, regionWeights] using hlazy
  have hv (i : walkRegion p f) : 0 ≤ v i := hf _
  have hmass : (∑ i, v i) ≤ 1 :=
    (walk_sum_region (walkRegion_support_subset hlazy) id rfl).trans_le hfmass
  have hnorm : (∑ i, v i ^ 2) = walkHeatNormSq f :=
    walk_sum_region (walkRegion_support_subset hlazy) (fun x => x ^ 2) (by norm_num)
  have hnext : (∑ i, (heatStepVector w v i) ^ 2) = walkHeatNormSq (f * p) :=
    walk_norm_step_region hlazy hsym
  constructor
  · rw [← hnext, ← hnorm]
    have hs := heat_step_sq_le v hw hws hwr hwl
    apply hs.trans
    have hE : 0 ≤ heatEnergy w v := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (hw i j) (sq_nonneg _)
    linarith
  · intro hlarge
    rw [← hnorm] at hlarge
    rw [← hnext, ← hnorm]
    apply heat_step_decay hw hws hwr hwl hh hv hmass hlarge
    intro s hss hs
    have hsupport (x : walkRegion p f) (hx : x ∈ s) : (x : G) ∈ f.coeff.support :=
      Finsupp.mem_support_iff.mpr (ne_of_gt (Finset.mem_filter.mp (hss hx)).2)
    rw [show w = regionWeights p f by rfl, region_exit_eq s hsupport]
    simpa using hcut (s.map ⟨Subtype.val, Subtype.val_injective⟩) (by simpa using hs)

/-- Uniform expansion at volume `V` gives an exponential alternative to the
reciprocal-volume bound for the squared mass of the nth convolution power. -/
theorem group_heat_upper {p : RealGroupAlgebra G} (hp : ∀ z, 0 ≤ p.coeff z)
    (hsym : ∀ z, p.coeff z⁻¹ = p.coeff z) (hlazy : 1/2 ≤ p.coeff 1)
    (hpmass : walkHeatMass p = 1) (hmass : ∀ n : ℕ, walkHeatMass (p ^ n) ≤ 1)
    {V : ℕ} (hV : 0 < V) {h : ℝ} (hh : 0 ≤ h)
    (hcut : ∀ S : Finset G, S.card ≤ V → h * S.card ≤ walkHeatExit p S) :
    ∀ n : ℕ, walkHeatNormSq (p ^ n) ≤ max (4 / (V : ℝ)) (Real.exp (-(h ^ 2 / 32) * n)) := by
  classical
  have hpos (n : ℕ) (x : G) : 0 ≤ (p ^ n).coeff x := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero, one_def]
      simp [Finsupp.single_apply, apply_ite]
    | succ n ih =>
      rw [pow_succ, coeff_mul_apply_left, Finsupp.sum]
      exact Finset.sum_nonneg fun g _ => mul_nonneg (ih g) (hp _)
  have hs (n : ℕ) := group_heat_step hp hsym hlazy hpmass (hpos n) (hmass n) hh hcut
  have hnonneg (n : ℕ) : 0 ≤ walkHeatNormSq (p ^ n) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hstart : walkHeatNormSq (p ^ 0) ≤ 1 := by
    simp [walkHeatNormSq, one_def, Finsupp.sum_single_index]
  apply heat_decay hstart hnonneg (antitone_nat_of_succ_le fun n => by rw [pow_succ]; exact (hs n).1)
  intro n hn
  rw [pow_succ]
  apply (hs n).2
  have hV' : 0 < (V : ℝ) := by exact_mod_cast hV
  exact ((div_lt_iff₀ hV').mp hn).le.trans_eq (mul_comm _ _)

end

end MO303786

end

/- WalkBasics.lean -/
section

namespace MO303786

open MonoidAlgebra

noncomputable def lazyWalk (R : Type*) [Field R] {G : Type*} [Group G]
    (s t : G) : MonoidAlgebra R G :=
  single 1 (1/2) + single s (1/8) + single s⁻¹ (1/8) +
    single t (1/8) + single t⁻¹ (1/8)

theorem right_lazyWalk_coeff {R G : Type*} [Field R] [Group G]
    (x : MonoidAlgebra R G) (s t g : G) :
    (x * lazyWalk R s t).coeff g =
      x.coeff g * (1/2) + x.coeff (g*s⁻¹) * (1/8) + x.coeff (g*s) * (1/8) +
        x.coeff (g*t⁻¹) * (1/8) + x.coeff (g*t) * (1/8) := by
  simp only [lazyWalk, mul_add, coeff_add, Finsupp.add_apply, coeff_mul_single_apply,
    inv_inv, inv_one, mul_one]

noncomputable def totalMass {G : Type*} [Group G] : MonoidAlgebra ℝ G →+* ℝ :=
  liftNCRingHom (RingHom.id ℝ) (1 : G →* ℝ) (fun _ _ => Commute.all _ _)

@[simp] theorem totalMass_single {G : Type*} [Group G] (g : G) (r : ℝ) :
    totalMass (single g r) = r := by simp [totalMass]

theorem totalMass_eq_sum {G : Type*} [Group G] (x : MonoidAlgebra ℝ G) :
    totalMass x = ∑ g ∈ x.coeff.support, x.coeff g := by
  conv_lhs => rw [← sum_coeff_single x]
  simp [Finsupp.sum]

@[simp] theorem lazyWalk_totalMass {G : Type*} [Group G] (s t : G) :
    totalMass (lazyWalk ℝ s t) = 1 := by
  norm_num [lazyWalk]

theorem lazyWalk_pow_nonneg {G : Type*} [Group G] (s t g : G) (n : ℕ) :
    0 ≤ ((lazyWalk ℝ s t)^n).coeff g := by
  induction n generalizing g with
  | zero =>
    classical
    rw [pow_zero, one_def, coeff_single_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ,right_lazyWalk_coeff]
    exact add_nonneg
      (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (ih _) (by norm_num))
        (mul_nonneg (ih _) (by norm_num))) (mul_nonneg (ih _) (by norm_num)))
        (mul_nonneg (ih _) (by norm_num))) (mul_nonneg (ih _) (by norm_num))

@[simp] theorem lazyWalk_pow_mass {G : Type*} [Group G] (s t : G) (n : ℕ) :
    ∑ g ∈ ((lazyWalk ℝ s t)^n).coeff.support, ((lazyWalk ℝ s t)^n).coeff g = 1 := by
  rw [← totalMass_eq_sum, map_pow, lazyWalk_totalMass, one_pow]

private theorem left_lazyWalk_coeff {R G : Type*} [Field R] [Group G]
    (x : MonoidAlgebra R G) (s t g : G) :
    (lazyWalk R s t * x).coeff g =
      (1/2) * x.coeff g + (1/8) * x.coeff (s⁻¹*g) + (1/8) * x.coeff (s*g) +
        (1/8) * x.coeff (t⁻¹*g) + (1/8) * x.coeff (t*g) := by
  simp only [lazyWalk, add_mul, coeff_add, Finsupp.add_apply, coeff_single_mul_apply,
    inv_inv, inv_one, one_mul]

theorem lazyWalk_pow_symm {G : Type*} [Group G] (s t g : G) (n : ℕ) :
    ((lazyWalk ℝ s t)^n).coeff g⁻¹ = ((lazyWalk ℝ s t)^n).coeff g := by
  induction n generalizing g with
  | zero =>
    classical
    have h : (1 : G) = g⁻¹ ↔ (1 : G) = g := by
      simpa only [inv_one] using (inv_inj (a := (1 : G)) (b := g))
    simp only [pow_zero, one_def, coeff_single_apply, h]
  | succ n ih =>
    conv_lhs => rw [pow_succ]
    conv_rhs => rw [pow_succ']
    rw [right_lazyWalk_coeff,left_lazyWalk_coeff]
    rw [show g⁻¹*s⁻¹=(s*g)⁻¹ by simp, show g⁻¹*s=(s⁻¹*g)⁻¹ by simp,
      show g⁻¹*t⁻¹=(t*g)⁻¹ by simp, show g⁻¹*t=(t⁻¹*g)⁻¹ by simp]
    simp_rw [ih]
    ring

theorem lazyWalk_even_return_eq_energy {G : Type*} [Group G] (s t : G) (n : ℕ) :
    ((lazyWalk ℝ s t)^(2*n)).coeff 1 =
      ∑ g ∈ ((lazyWalk ℝ s t)^n).coeff.support, (((lazyWalk ℝ s t)^n).coeff g)^2 := by
  rw [two_mul,pow_add,coeff_mul_apply_left,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [mul_one,lazyWalk_pow_symm, pow_two]

end MO303786

end

/- WalkHeatUpper.lean -/
section

namespace MO303786

open MonoidAlgebra
open scoped Classical

variable {G : Type*} [Group G]

noncomputable def heatDirectionEscape (F : Finset G) (g : G) : Finset G := by
  classical
  exact F.filter (fun x => x * g ∉ F)

private theorem lazyWalk_diag_ge (s t : G) : 1 / 2 ≤ (lazyWalk ℝ s t).coeff 1 := by
  classical
  simp only [lazyWalk, coeff_add, Finsupp.add_apply, coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

private theorem lazyWalk_direction_ge (s t g : G)
    (hg : g = s ∨ g = s⁻¹ ∨ g = t ∨ g = t⁻¹) : 1 / 8 ≤ (lazyWalk ℝ s t).coeff g := by
  classical
  rcases hg with rfl | rfl | rfl | rfl <;>
    simp only [lazyWalk, coeff_add, Finsupp.add_apply, coeff_single, Finsupp.single_apply] <;>
    split_ifs <;> norm_num

/-- Each allowed generator direction contributes at least one eighth of its
number of exits to the total one-step cut mass. -/
theorem lazyWalk_heatExit_ge_direction (s t g : G)
    (hg : g = s ∨ g = s⁻¹ ∨ g = t ∨ g = t⁻¹) (F : Finset G) :
    (1 / 8 : ℝ) * (heatDirectionEscape F g).card ≤ walkHeatExit (lazyWalk ℝ s t) F := by
  classical
  let p := lazyWalk ℝ s t
  have hp (z : G) : 0 ≤ p.coeff z := by simpa [p] using lazyWalk_pow_nonneg s t z 1
  have hd : 1 / 8 ≤ p.coeff g := lazyWalk_direction_ge s t g hg
  have hmem : g ∈ p.coeff.support := Finsupp.mem_support_iff.mpr (by linarith)
  have hcard : (1 / 8 : ℝ) * (heatDirectionEscape F g).card =
      ∑ x ∈ F, if x * g ∈ F then 0 else 1/8 := by
    rw [heatDirectionEscape, mul_comm (1/8 : ℝ), ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    split_ifs <;> simp_all
  rw [hcard]
  change (∑ x ∈ F, if x * g ∈ F then 0 else 1/8) ≤
    ∑ x ∈ F, ∑ j ∈ p.coeff.support, if x * j ∈ F then 0 else p.coeff j
  apply Finset.sum_le_sum
  intro x hx
  calc
    _ ≤ if x * g ∈ F then 0 else p.coeff g := by split_ifs <;> simp_all
    _ ≤ ∑ j ∈ p.coeff.support, if x * j ∈ F then 0 else p.coeff j := by
      refine Finset.single_le_sum (f := fun j => if x * j ∈ F then 0 else p.coeff j) ?_ hmem
      intro j hj
      split_ifs
      · exact le_rfl
      · exact hp j

/-- Small finite sets with a single escaping generator yield an upper bound
for the even-time return probability. -/
theorem lazyWalk_even_return_upper (s t : G) {V : ℕ} (hV : 0 < V) {h : ℝ} (hh : 0 ≤ h)
    (hexpand : ∀ F : Finset G, F.card ≤ V → ∃ g,
      (g = s ∨ g = s⁻¹ ∨ g = t ∨ g = t⁻¹) ∧
      h * F.card ≤ (heatDirectionEscape F g).card) :
    ∀ n : ℕ, ((lazyWalk ℝ s t) ^ (2*n)).coeff 1 ≤
      max (4 / (V : ℝ)) (Real.exp (-((h / 8) ^ 2 / 32) * n)) := by
  classical
  intro n
  rw [lazyWalk_even_return_eq_energy]
  have hcut (F : Finset G) (hF : F.card ≤ V) :
      (h / 8) * F.card ≤ walkHeatExit (lazyWalk ℝ s t) F := by
    obtain ⟨g, hg, hgc⟩ := hexpand F hF
    have hz := lazyWalk_heatExit_ge_direction s t g hg F
    linarith
  have hp (z : G) : 0 ≤ (lazyWalk ℝ s t).coeff z := by simpa using lazyWalk_pow_nonneg s t z 1
  have hsym (z : G) : (lazyWalk ℝ s t).coeff z⁻¹ = (lazyWalk ℝ s t).coeff z := by
    simpa using lazyWalk_pow_symm s t z 1
  have hmass (k : ℕ) : walkHeatMass ((lazyWalk ℝ s t) ^ k) = 1 :=
    lazyWalk_pow_mass s t k
  exact group_heat_upper hp hsym (lazyWalk_diag_ge s t) (by simpa using hmass 1)
    (fun k => (hmass k).le) hV (by positivity) hcut n

end MO303786

end

/- LampReturnUpper.lean -/
section

namespace MO303786

open scoped Classical

noncomputable def lampReturn (D : Set ℤ) (n : ℕ) : ℝ :=
  ((lazyWalk ℝ (positionStep D) (lampStep D))^(2*n)).coeff 1

theorem lamp_return_upper (D : Set ℤ) (R : ℕ) (hR : 0 < R)
    (gaps : Finset ℕ) (hg0 : gaps.Nonempty)
    (hg : ∀ d ∈ gaps, 0 < d ∧ d ≤ 2*R ∧ (d : ℤ) ∈ D) (n : ℕ) :
    lampReturn D n ≤
      max (8*Real.exp (-(Real.log 2) * ((R*gaps.card : ℕ) : ℝ)))
        (Real.exp (-(n : ℝ)/(4000000*(R : ℝ)^2))) := by
  classical
  let I := markedPairs R gaps
  let m := R*gaps.card
  let L := 16*R+4
  have hI : I.card = m := markedPairs_card R gaps
  have hm : 0 < m := Nat.mul_pos hR (Finset.card_pos.mpr hg0)
  have hV : 0 < 2^(m-1) := by positivity
  have hcut (F : Finset (LampGroup D)) (hF : F.card ≤ 2^(m-1)) :
      ∃ g, (g = positionStep D ∨ g = (positionStep D)⁻¹ ∨
        g = lampStep D ∨ g = (lampStep D)⁻¹) ∧
        (1/(2*(L : ℝ)))*F.card ≤ (heatDirectionEscape F g).card := by
    by_cases hF0 : F.Nonempty
    · have hs : F.card < 2^I.card := by
        rw [hI]
        exact hF.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
      obtain ⟨g, hg1, hg2⟩ := exists_walk_escape D F I hF0 hs L (by dsimp [L]; positivity)
        (markedPairs_short hg)
      have he : heatDirectionEscape F g = escape F g := by
        ext x
        simp [heatDirectionEscape, escape]
      exact ⟨g, mem_walkGenerators.mp hg1, by simpa [div_eq_mul_inv,mul_comm,he] using hg2⟩
    · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF0
      exact ⟨positionStep D,Or.inl rfl,by simp [he]⟩
  have h := lazyWalk_even_return_upper (positionStep D) (lampStep D) hV
    (show 0 ≤ 1/(2*(L:ℝ)) by positivity) hcut n
  refine h.trans (max_le_max ?_ ?_)
  · have hm' : m-1+1 = m := by omega
    have hpow : (2:ℝ)^m = (2:ℝ)^(m-1)*2 := by
      conv_lhs => rw [← hm', pow_succ]
    change (4:ℝ) / (2^(m-1) : ℕ) ≤ 8 * Real.exp (-Real.log 2 * (m : ℝ))
    rw [Nat.cast_pow, Nat.cast_ofNat, neg_mul, Real.exp_neg, mul_comm (Real.log 2) (m : ℝ), Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0:ℝ)<2), hpow]
    exact le_of_eq (by field_simp; ring)
  · apply Real.exp_le_exp.mpr
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hLpos : (0:ℝ) < L := by dsimp [L]; positivity
    have hLR : (L : ℝ) ≤ 20*(R : ℝ) := by
      dsimp [L]
      push_cast
      linarith
    have hLsq : (L:ℝ)^2 ≤ 400*(R:ℝ)^2 := by
      have h := pow_le_pow_left₀ hLpos.le hLR 2
      nlinarith [h]
    have hN : (0:ℝ) ≤ n := by positivity
    have hden : 8192*(L:ℝ)^2 ≤ 4000000*(R:ℝ)^2 := by
      nlinarith [sq_nonneg (R:ℝ)]
    have heq : (1/(2*(L:ℝ))/8)^2/32 = 1/(8192*(L:ℝ)^2) := by
      field_simp; ring
    rw [heq]
    have hf : (n:ℝ)/(4000000*(R:ℝ)^2) ≤ (n:ℝ)/(8192*(L:ℝ)^2) :=
      div_le_div_of_nonneg_left hN (by positivity) hden
    calc
      _ = -((n:ℝ)/(8192*(L:ℝ)^2)) := by simp only [div_eq_mul_inv, one_mul]; ring
      _ ≤ -((n:ℝ)/(4000000*(R:ℝ)^2)) := neg_le_neg hf
      _ = _ := by ring

end MO303786

end

/- LampBoxTest.lean -/
section

namespace MO303786

open scoped Classical BigOperators

set_option maxHeartbeats 300000 in
noncomputable def lampBoxEmbedding (D : Set ℤ) : (LampState D × ℤ) ↪ LampGroup D :=
  ((Equiv.prodCongr (Equiv.refl _) Multiplicative.ofAdd).trans
    SemidirectProduct.equivProd.symm).toEmbedding

set_option maxHeartbeats 300000 in
@[simp] theorem lampBoxEmbedding_left (D : Set ℤ) (x : LampState D × ℤ) :
    (lampBoxEmbedding D x).left = x.1 := rfl

set_option maxHeartbeats 300000 in
@[simp] theorem lampBoxEmbedding_right (D : Set ℤ) (x : LampState D × ℤ) :
    (lampBoxEmbedding D x).right.toAdd = x.2 := rfl

set_option maxHeartbeats 300000 in
noncomputable def lampBoxRegion (D : Set ℤ) (R : ℕ) (A : Finset (LampState D)) :
    Finset (LampGroup D) :=
  (A ×ˢ heatTentInterval R).map (lampBoxEmbedding D)

set_option maxHeartbeats 300000 in
theorem lampBoxRegion_card (D : Set ℤ) (R : ℕ) (A : Finset (LampState D)) :
    (lampBoxRegion D R A).card = A.card * (heatTentInterval R).card := by
  simp [lampBoxRegion]

set_option maxHeartbeats 300000 in
noncomputable def lampBoxWidth (D : Set ℤ) (R : ℕ) : ℕ :=
  R^2 * (Fintype.card (BoxIndex D R) + 1) + 1

set_option maxHeartbeats 300000 in
theorem lampBoxWidth_pos (D : Set ℤ) (R : ℕ) : 0 < lampBoxWidth D R := by simp [lampBoxWidth]

set_option maxHeartbeats 300000 in
theorem lampBox_core_card_ratio (D : Set ℤ) (R : ℕ) (hR : 0 < R) :
    let M := lampBoxWidth D R
    (1 - 1 / (R : ℝ)^2) * (tapeBox D R M).card ≤ (tapeCore D R M).card := by
  let M := lampBoxWidth D R
  let X := tapeBox D R M
  let Y := tapeCore D R M
  let c := Fintype.card (BoxIndex D R)
  let d := (X \ Y).card
  change (1 - 1 / (R : ℝ)^2) * X.card ≤ Y.card
  have hM := lampBoxWidth_pos D R
  have h := tapeExterior_mul_card_le D R M hM
  change M * d ≤ c * X.card at h
  have hl : R^2 * (c+1) ≤ M := by dsimp [M, c, lampBoxWidth]; omega
  have h' : (c+1) * (R^2 * d) ≤ (c+1)*X.card := by
    calc
      _ = (R^2*(c+1))*d := by ring
      _ ≤ M*d := Nat.mul_le_mul_right d hl
      _ ≤ c*X.card := h
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hc : R^2 * d ≤ X.card := Nat.le_of_mul_le_mul_left h' (Nat.succ_pos _)
  have hcr : (R : ℝ)^2 * d ≤ (X.card : ℝ) := by exact_mod_cast hc
  have hrpos : 0 < (R : ℝ)^2 := by exact pow_pos (by exact_mod_cast hR) 2
  have hd : (d : ℝ) ≤ (X.card : ℝ) / (R : ℝ)^2 := (le_div_iff₀ hrpos).mpr (by
    simpa only [mul_comm] using hcr)
  have hsum := Finset.card_sdiff_add_card_eq_card (tapeCore_subset_tapeBox D R M)
  change d + Y.card = X.card at hsum
  have hsumr : (d : ℝ) + (Y.card : ℝ) = (X.card : ℝ) := by exact_mod_cast hsum
  rw [sub_mul, one_mul, one_div_mul_eq_div]
  linarith

set_option maxHeartbeats 300000 in
noncomputable def lampBoxTestValue (D : Set ℤ) (R M : ℕ) (x : LampGroup D) : ℝ :=
  if x.left ∈ tapeBox D R M then heatTent R x.right.toAdd else 0

set_option maxHeartbeats 300000 in
theorem lampBoxTestValue_of_mem {D : Set ℤ} {R M : ℕ} {x : LampGroup D}
    (hx : x.left ∈ tapeBox D R M) :
    lampBoxTestValue D R M x = heatTent R x.right.toAdd := by
  unfold lampBoxTestValue
  rw [if_pos hx]

set_option maxHeartbeats 300000 in
theorem lampBoxTestValue_nonneg (D : Set ℤ) (R M : ℕ) (x : LampGroup D) :
    0 ≤ lampBoxTestValue D R M x := by
  unfold lampBoxTestValue
  split_ifs
  · exact heatTent_nonneg _ _
  · exact le_rfl

set_option maxHeartbeats 300000 in
theorem lampBoxTestValue_ne_zero_support {D : Set ℤ} {R M : ℕ} {x : LampGroup D}
    (hx : lampBoxTestValue D R M x ≠ 0) :
    x ∈ lampBoxRegion D R (tapeBox D R M) := by
  have hleft : x.left ∈ tapeBox D R M := by
    by_contra hn
    exact hx (if_neg hn)
  have hright : x.right.toAdd ∈ heatTentInterval R := by
    by_contra hn
    apply hx
    rw [lampBoxTestValue, if_pos hleft, heatTent_zero_of_not_mem R _ hn]
  exact Finset.mem_map.mpr ⟨(x.left, x.right.toAdd), Finset.mem_product.mpr ⟨hleft, hright⟩,
    by cases x; rfl⟩

set_option maxHeartbeats 300000 in
noncomputable def lampBoxTest (D : Set ℤ) (R M : ℕ) : MonoidAlgebra ℝ (LampGroup D) :=
  MonoidAlgebra.ofCoeff (Finsupp.onFinset (lampBoxRegion D R (tapeBox D R M))
    (lampBoxTestValue D R M) (fun _ ↦ lampBoxTestValue_ne_zero_support))

set_option maxHeartbeats 300000 in
@[simp] theorem lampBoxTest_coeff (D : Set ℤ) (R M : ℕ) (x : LampGroup D) :
    (lampBoxTest D R M).coeff x = lampBoxTestValue D R M x := by
  rw [lampBoxTest, MonoidAlgebra.coeff_ofCoeff, Finsupp.onFinset_apply]

set_option maxHeartbeats 300000 in
theorem lampBoxTest_support_subset (D : Set ℤ) (R M : ℕ) :
    (lampBoxTest D R M).coeff.support ⊆ lampBoxRegion D R (tapeBox D R M) := by
  rw [lampBoxTest, MonoidAlgebra.coeff_ofCoeff]
  exact Finsupp.support_onFinset_subset (hf := fun _ ↦ lampBoxTestValue_ne_zero_support)


set_option maxHeartbeats 300000 in
private theorem sum_lampBoxTest_mul (D : Set ℤ) (R M : ℕ) (g : LampGroup D → ℝ) :
    ∑ x ∈ (lampBoxTest D R M).coeff.support, (lampBoxTest D R M).coeff x * g x =
      ∑ x ∈ lampBoxRegion D R (tapeBox D R M), (lampBoxTest D R M).coeff x * g x := by
  apply Finset.sum_subset (lampBoxTest_support_subset D R M)
  intro x _ hx
  rw [Finsupp.notMem_support_iff.mp hx, zero_mul]

set_option maxHeartbeats 300000 in
private theorem sum_region_left {D : Set ℤ} (R : ℕ) (A : Finset (LampState D)) (f : ℤ → ℝ) :
    ∑ x ∈ lampBoxRegion D R A, f x.right.toAdd =
      A.card * ∑ s ∈ heatTentInterval R, f s := by
  simp [lampBoxRegion, Finset.sum_product, nsmul_eq_mul]

set_option maxHeartbeats 300000 in
theorem lampBoxTest_sqSum (D : Set ℤ) (R M : ℕ) :
    ∑ x ∈ (lampBoxTest D R M).coeff.support, ((lampBoxTest D R M).coeff x)^2 =
      (tapeBox D R M).card * ∑ s ∈ heatTentInterval R, (heatTent R s)^2 := by
  simp only [pow_two]
  rw [sum_lampBoxTest_mul]
  rw [← sum_region_left]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
  have hp₁ : (lampBoxEmbedding D p).left ∈ tapeBox D R M := by
    rw [lampBoxEmbedding_left]
    exact (Finset.mem_product.mp hp).1
  simp only [lampBoxTest_coeff, lampBoxTestValue_of_mem hp₁, lampBoxEmbedding_right]

set_option maxHeartbeats 300000 in
/-- Correlation of the box test with the positive head move. -/
theorem lampBoxTest_position_correlation (D : Set ℤ) (R M : ℕ) :
    ∑ x ∈ (lampBoxTest D R M).coeff.support,
      (lampBoxTest D R M).coeff x * (lampBoxTest D R M).coeff (x * positionStep D) =
      (tapeBox D R M).card *
        ∑ s ∈ heatTentInterval R, heatTent R s * heatTent R (s+1) := by
  rw [sum_lampBoxTest_mul]
  rw [← sum_region_left]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
  have hp₁ : (lampBoxEmbedding D p).left ∈ tapeBox D R M := by
    rw [lampBoxEmbedding_left]
    exact (Finset.mem_product.mp hp).1
  have hp₂ : ((lampBoxEmbedding D p) * positionStep D).left ∈ tapeBox D R M := by
    rwa [positionStep_mul_left]
  simp only [lampBoxTest_coeff, lampBoxTestValue_of_mem hp₁, lampBoxTestValue_of_mem hp₂,
    positionStep_mul_right, lampBoxEmbedding_right]

set_option maxHeartbeats 300000 in
/-- Correlation of the box test with a lamp move, bounded using the inner box. -/
theorem lampBoxTest_lamp_correlation (D : Set ℤ) (R M : ℕ) (hM : 0 < M) :
    (tapeCore D R M).card * ∑ s ∈ heatTentInterval R, (heatTent R s)^2 ≤
      ∑ x ∈ (lampBoxTest D R M).coeff.support,
        (lampBoxTest D R M).coeff x * (lampBoxTest D R M).coeff (x * lampStep D) := by
  rw [sum_lampBoxTest_mul]
  rw [← sum_region_left]
  have hsub : lampBoxRegion D R (tapeCore D R M) ⊆ lampBoxRegion D R (tapeBox D R M) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
    exact Finset.mem_map.mpr ⟨p, Finset.mem_product.mpr
      ⟨tapeCore_subset_tapeBox D R M hl, hr⟩, rfl⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ ↦ ?_))
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
    have ho : (lampBoxEmbedding D p).left ∈ tapeBox D R M := by
      rw [lampBoxEmbedding_left]
      exact tapeCore_subset_tapeBox D R M hl
    have ht : ((lampBoxEmbedding D p) * lampStep D).left ∈ tapeBox D R M := by
      rw [lampStep_mul_left, lampBoxEmbedding_left, lampBoxEmbedding_right]
      exact pointLamp_preserves_tapeCore hM hl hr
    simp only [lampBoxTest_coeff, lampBoxTestValue_of_mem ho, lampBoxTestValue_of_mem ht,
      lampStep_mul_right, lampBoxEmbedding_right, pow_two]
  · simpa only [lampBoxTest_coeff] using mul_nonneg (lampBoxTestValue_nonneg D R M x)
      (lampBoxTestValue_nonneg D R M (x * lampStep D))

end MO303786

end

/- LazyRayleigh.lean -/
section

namespace MO303786

open scoped BigOperators Classical

noncomputable def walkCorrelation {G : Type*} [Group G]
    (f : MonoidAlgebra ℝ G) (s : G) : ℝ :=
  ∑ x ∈ f.coeff.support, f.coeff x * f.coeff (x*s)

theorem walkCorrelation_inv {G : Type*} [Group G] (f : MonoidAlgebra ℝ G) (s : G) :
    walkCorrelation f s⁻¹ = walkCorrelation f s := by
  let F := f.coeff.support
  let A := F.filter (fun x ↦ x*s ∈ F)
  let B := F.filter (fun x ↦ x*s⁻¹ ∈ F)
  let shift : G ↪ G := (Equiv.mulRight s).toEmbedding
  have hmap : A.map shift = B := by
    ext y
    rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.mp hx
      change x*s ∈ F ∧ (x*s)*s⁻¹ ∈ F
      exact ⟨hx₂, by simpa using hx₁⟩
    · rintro ⟨hy₁, hy₂⟩
      refine ⟨y*s⁻¹, Finset.mem_filter.mpr ⟨hy₂, ?_⟩, ?_⟩
      · simpa using hy₁
      · change (y*s⁻¹)*s = y
        simp
  have hA : ∑ x ∈ A, f.coeff x * f.coeff (x*s) = walkCorrelation f s := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hnot
    have hzero : f.coeff (x*s) = 0 := Finsupp.notMem_support_iff.mp
      (fun h ↦ hnot (Finset.mem_filter.mpr ⟨hx,h⟩))
    simp [hzero]
  have hB : ∑ x ∈ B, f.coeff x * f.coeff (x*s⁻¹) = walkCorrelation f s⁻¹ := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hnot
    have hzero : f.coeff (x*s⁻¹) = 0 := Finsupp.notMem_support_iff.mp
      (fun h ↦ hnot (Finset.mem_filter.mpr ⟨hx,h⟩))
    simp [hzero]
  rw [← hB, ← hA, ← hmap, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  change f.coeff (x*s) * f.coeff ((x*s)*s⁻¹) = _
  simp [mul_comm]

theorem lazyWalk_rayleigh_eq {G : Type*} [Group G] (f : MonoidAlgebra ℝ G) (s t : G) :
    ∑ x ∈ f.coeff.support, f.coeff x * (f * lazyWalk ℝ s t).coeff x =
      (1/2) * (∑ x ∈ f.coeff.support, (f.coeff x)^2) +
        (1/4) * (walkCorrelation f s + walkCorrelation f t) := by
  have hterm (x : G) : f.coeff x * (f * lazyWalk ℝ s t).coeff x =
      (1/2) * (f.coeff x)^2 + (1/8) * (f.coeff x * f.coeff (x*s⁻¹)) +
        (1/8) * (f.coeff x * f.coeff (x*s)) +
        (1/8) * (f.coeff x * f.coeff (x*t⁻¹)) +
        (1/8) * (f.coeff x * f.coeff (x*t)) := by
    rw [right_lazyWalk_coeff]
    ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  change (1/2) * (∑ x ∈ f.coeff.support, (f.coeff x)^2) +
      (1/8) * walkCorrelation f s⁻¹ + (1/8) * walkCorrelation f s +
      (1/8) * walkCorrelation f t⁻¹ + (1/8) * walkCorrelation f t = _
  rw [walkCorrelation_inv, walkCorrelation_inv]
  ring

end MO303786

end

/- HeatLower.lean -/
section

namespace MO303786

theorem geometric_of_logConvex (a : ℕ → ℝ) (r : ℝ)
    (ha₀ : 0 < a 0) (hr : 0 < r) (ha₁ : r * a 0 ≤ a 1)
    (hlog : ∀ n, a (n + 1)^2 ≤ a n * a (n + 2)) :
    ∀ k, a 0 * r^k ≤ a k := by
  have hrate (n : ℕ) : 0 < a n ∧ r * a n ≤ a (n + 1) := by
    induction n with
    | zero => exact ⟨ha₀, ha₁⟩
    | succ n ih =>
      have hp : 0 < a (n + 1) := (mul_pos hr ih.1).trans_le ih.2
      refine ⟨hp, le_of_mul_le_mul_left ?_ ih.1⟩
      calc
        _ = (r * a n) * a (n + 1) := by ring
        _ ≤ a (n + 1)^2 := by simpa [pow_two] using
          mul_le_mul_of_nonneg_right ih.2 hp.le
        _ ≤ _ := hlog n
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, mul_comm (a 0 * r^k) r]
    exact (mul_le_mul_of_nonneg_left ih hr.le).trans (hrate k).2

open scoped InnerProductSpace

/-- An initial Rayleigh bound for a symmetric operator gives a power bound for every
even spectral moment. -/
theorem even_moment_ge_of_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : E →ₗ[ℝ] E) (hQ : Q.IsSymmetric) (f : E) (hf : f ≠ 0) (r : ℝ)
    (hr : 0 < r) (hfirst : r * ⟪f, f⟫_ℝ ≤ ⟪f, Q f⟫_ℝ) (k : ℕ) :
    ⟪f, f⟫_ℝ * r^(2*k) ≤ ⟪(Q^k) f, (Q^k) f⟫_ℝ := by
  let u (n : ℕ) := (Q ^ n) f
  let a (n : ℕ) := ⟪u n, u n⟫_ℝ
  have hzero : u 0 = f := by simp [u]
  have hs (n : ℕ) : u (n + 1) = Q (u n) := by simp [u, pow_succ']
  have ha₀ : 0 < a 0 := by
    dsimp [a]
    rw [hzero, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hf) 2
  have hCS := real_inner_mul_inner_self_le f (Q f)
  have hstart : r^2 * a 0 ≤ a 1 := by
    have hp : 0 ≤ r * ⟪f, f⟫_ℝ := mul_nonneg hr.le real_inner_self_nonneg
    have hh := mul_self_le_mul_self hp hfirst
    apply le_of_mul_le_mul_left _ ha₀
    calc
      _ = (r * ⟪f, f⟫_ℝ) * (r * ⟪f, f⟫_ℝ) := by simp [a, hzero]; ring
      _ ≤ _ := hh
      _ ≤ a 0 * a 1 := by simpa [a, hs, hzero] using hCS
  have hlog (n : ℕ) : a (n+1)^2 ≤ a n * a (n+2) := by
    have hinner : ⟪u n, u (n+2)⟫_ℝ = a (n+1) := by
      rw [show n+2 = n+1+1 by omega, hs (n+1), ← hQ (u n) (u (n+1)), ← hs n]
    simpa only [hinner, pow_two, a] using real_inner_mul_inner_self_le (u n) (u (n+2))
  simpa only [a, hzero, u, ← pow_mul] using
    geometric_of_logConvex a (r^2) ha₀ (pow_pos hr 2) hstart hlog k

/-- Divide the spectral-moment estimate by a positive support cardinal. -/
theorem return_ge_of_even_moment_upper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : E →ₗ[ℝ] E) (hQ : Q.IsSymmetric) (f : E) (hf : f ≠ 0) (r V p : ℝ)
    (hr : 0 < r) (hV : 0 < V) (hfirst : r * ⟪f, f⟫_ℝ ≤ ⟪f, Q f⟫_ℝ) (k : ℕ)
    (hupper : ⟪(Q^k) f, (Q^k) f⟫_ℝ ≤ ⟪f, f⟫_ℝ * (V*p)) :
    r^(2*k) / V ≤ p := by
  have hnorm : 0 < ⟪f, f⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hf) 2
  apply (div_le_iff₀ hV).2
  rw [mul_comm p V]
  exact le_of_mul_le_mul_left ((even_moment_ge_of_inner Q hQ f hf r hr hfirst k).trans hupper) hnorm

theorem exp_neg_four_mul_le_even_pow {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (k : ℕ) :
    Real.exp (-4 * δ * k) ≤ (1 - δ)^(2*k) := by
  have hpos : 0 < 1 - δ := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (1 - δ)⁻¹ by positivity)
  rw [Real.log_inv] at h
  have hdiv : (1-δ)⁻¹ - 1 ≤ 2*δ := by
    rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith [mul_nonneg hδ (show 0 ≤ 1-2*δ by linarith)]
  have hlog : -2*δ ≤ Real.log (1-δ) := by linarith
  rw [← Real.exp_log hpos, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (k : ℝ) by positivity)]

end MO303786

end

/- GroupHeatLower.lean -/
section

namespace MO303786

open MonoidAlgebra
open scoped BigOperators Classical

noncomputable section

variable {G : Type*} [Group G]

/-- The coefficient pairing of two finitely supported real vectors. -/
def walkInner (f g : RealGroupAlgebra G) : ℝ := f.coeff.sum (fun x a => a * g.coeff x)

@[simp] theorem walkInner_self (f : RealGroupAlgebra G) : walkInner f f = walkHeatNormSq f := by
  simp [walkInner, walkHeatNormSq, Finsupp.sum, pow_two]

private theorem walkInner_on {f g : RealGroupAlgebra G} {S : Finset G}
    (hS : f.coeff.support ⊆ S) : walkInner f g = ∑ a ∈ S, f.coeff a * g.coeff a := by
  apply Finsupp.sum_of_support_subset _ hS
  simp

private theorem walkNormSq_on {f : RealGroupAlgebra G} {S : Finset G}
    (hS : f.coeff.support ⊆ S) : walkHeatNormSq f = ∑ a ∈ S, f.coeff a ^ 2 := by
  apply Finsupp.sum_of_support_subset _ hS
  simp

theorem walkInner_comm (f g : RealGroupAlgebra G) : walkInner f g = walkInner g f := by
  classical
  rw [walkInner_on (S := f.coeff.support ∪ g.coeff.support) Finset.subset_union_left,
    walkInner_on (S := f.coeff.support ∪ g.coeff.support) Finset.subset_union_right]
  simp only [mul_comm]

theorem walkInner_sq_le (f g : RealGroupAlgebra G) :
    walkInner f g ^ 2 ≤ walkHeatNormSq f * walkHeatNormSq g := by
  classical
  rw [walkInner_on (S := f.coeff.support ∪ g.coeff.support) Finset.subset_union_left,
    walkNormSq_on (S := f.coeff.support ∪ g.coeff.support) Finset.subset_union_left,
    walkNormSq_on (S := f.coeff.support ∪ g.coeff.support) Finset.subset_union_right]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Right convolution with a symmetric measure is symmetric for the real
coefficient pairing. -/
theorem walkInner_mul_right (f g p : RealGroupAlgebra G)
    (hp : ∀ x, p.coeff x⁻¹ = p.coeff x) : walkInner (f * p) g = walkInner f (g * p) := by
  classical
  rw [walkInner_comm (f * p) g]
  simp only [walkInner, Finsupp.sum, coeff_mul_apply_left, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  rw [show y⁻¹ * x = (x⁻¹ * y)⁻¹ by simp, hp]
  ring

/-- The return at any location after an even number of steps is bounded by
the return at the identity. -/
theorem walk_even_coeff_le {p : RealGroupAlgebra G} (n : ℕ)
    (hsym : ∀ x, (p ^ n).coeff x⁻¹ = (p ^ n).coeff x) (x : G) :
    (p ^ (2*n)).coeff x ≤ (p ^ (2*n)).coeff 1 := by
  classical
  let q := p ^ n
  have he : (p ^ (2*n)).coeff 1 = walkHeatNormSq q := by
    rw [two_mul, pow_add, coeff_mul_apply_left, Finsupp.sum, walkHeatNormSq, Finsupp.sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [mul_one, hsym, pow_two]
  let e : G ↪ G := ⟨fun y => y⁻¹ * x, fun a b h => inv_injective (mul_right_cancel h)⟩
  have hb : (∑ y ∈ q.coeff.support, q.coeff (y⁻¹ * x) ^ 2) ≤ walkHeatNormSq q := by
    calc
      _ = ∑ a ∈ q.coeff.support.map e, q.coeff a ^ 2 :=
        (Finset.sum_map q.coeff.support e (fun z => q.coeff z ^ 2)).symm
      _ ≤ ∑ a ∈ q.coeff.support.map e ∪ q.coeff.support, q.coeff a ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun a _ _ => sq_nonneg _
      _ = _ := (walkNormSq_on Finset.subset_union_right).symm
  have ht (y : G) : 2 * (q.coeff y * q.coeff (y⁻¹ * x)) ≤
      q.coeff y ^ 2 + q.coeff (y⁻¹ * x) ^ 2 := by
    nlinarith [sq_nonneg (q.coeff y - q.coeff (y⁻¹ * x))]
  have hsum := Finset.sum_le_sum (s := q.coeff.support) (fun y _ => ht y)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [show (∑ a ∈ q.coeff.support, q.coeff a ^ 2) = walkHeatNormSq q by rfl] at hsum
  rw [he, two_mul, pow_add, coeff_mul_apply_left, Finsupp.sum]
  change (∑ y ∈ q.coeff.support, q.coeff y * q.coeff (y⁻¹ * x)) ≤ walkHeatNormSq q
  linarith

private theorem walkInner_pow_bound {f p : RealGroupAlgebra G} (hf : ∀ x, 0 ≤ f.coeff x)
    (n : ℕ) (hsym : ∀ x, (p ^ n).coeff x⁻¹ = (p ^ n).coeff x) :
    walkInner f (f * p ^ (2*n)) ≤ ((p ^ (2*n)).coeff 1) *
      ((f.coeff.support.card : ℝ) * walkHeatNormSq f) := by
  classical
  let r := p ^ (2*n)
  have hr : 0 ≤ r.coeff 1 := by
    dsimp [r]
    rw [two_mul, pow_add, coeff_mul_apply_left, Finsupp.sum]
    apply Finset.sum_nonneg
    intro x hx
    rw [mul_one, hsym]
    exact mul_self_nonneg _
  have hsum : walkInner f (f * r) ≤ r.coeff 1 * (walkHeatMass f)^2 := by
    simp only [walkInner, Finsupp.sum, coeff_mul_apply_left, walkHeatMass, Finset.mul_sum]
    calc
      _ ≤ ∑ x ∈ f.coeff.support, ∑ y ∈ f.coeff.support,
          f.coeff x * (f.coeff y * r.coeff 1) := by
        apply Finset.sum_le_sum
        intro x hx
        apply Finset.sum_le_sum
        intro y hy
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (walk_even_coeff_le n hsym _) (hf y)) (hf x)
      _ = _ := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hmass : (walkHeatMass f)^2 ≤ (f.coeff.support.card : ℝ) * walkHeatNormSq f := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq f.coeff.support (fun _ => (1 : ℝ)) f.coeff
    simpa [walkHeatMass, walkHeatNormSq, Finsupp.sum] using hh
  exact hsum.trans (mul_le_mul_of_nonneg_left hmass hr)

set_option maxHeartbeats 600000 in
/-- Rayleigh bounds for a finitely supported nonnegative test function give
a lower bound on each even return probability. -/
theorem group_heat_lower {f p : RealGroupAlgebra G} {r : ℝ} (hr : 0 < r)
    (hf : ∀ x, 0 ≤ f.coeff x) (hfpos : 0 < walkHeatNormSq f)
    (hsym : ∀ (n : ℕ) x, (p ^ n).coeff x⁻¹ = (p ^ n).coeff x)
    (hray : r * walkHeatNormSq f ≤ walkInner f (f * p)) (n : ℕ) :
    r ^ (2*n) / (f.coeff.support.card : ℝ) ≤ (p ^ (2*n)).coeff 1 := by
  classical
  let u := fun k : ℕ => f * p^k
  let a := fun k : ℕ => walkHeatNormSq (u k)
  have hu0 : u 0 = f := by simp [u]
  have hu (k : ℕ) : u (k + 1) = u k * p := by simp [u, pow_succ, mul_assoc]
  have hp (x : G) : p.coeff x⁻¹ = p.coeff x := by simpa using hsym 1 x
  have ha0 : a 0 = walkHeatNormSq f := congrArg walkHeatNormSq hu0
  have ha0pos : 0 < a 0 := ha0.symm ▸ hfpos
  have ha1 : r ^ 2 * a 0 ≤ a 1 := by
    have hsq : (r * a 0)^2 ≤ (walkInner f (f * p))^2 :=
      pow_le_pow_left₀ (by rw [ha0]; positivity) (by simpa only [ha0] using hray) 2
    have hcs := walkInner_sq_le f (f * p)
    have hi : a 1 = walkHeatNormSq (f * p) := by simp [a,u]
    rw [← ha0, ← hi] at hcs
    apply le_of_mul_le_mul_left _ ha0pos
    calc
      _ = (r * a 0)^2 := by ring
      _ ≤ _ := hsq.trans hcs
  have hlog (k : ℕ) : a (k + 1)^2 ≤ a k * a (k + 2) := by
    have ha : walkInner (u k) (u (k + 2)) = a (k + 1) := by
      rw [show k + 2 = k + 1 + 1 by omega, hu (k+1), ← walkInner_mul_right _ _ p hp, ← hu,
        walkInner_self]
    simpa only [ha, a] using walkInner_sq_le (u k) (u (k + 2))
  have hgeom : walkHeatNormSq f * r ^ (2*n) ≤ walkHeatNormSq (f * p^n) := by
    simpa only [ha0, ← pow_mul, a, u] using
      geometric_of_logConvex a (r^2) (by simpa only [ha0] using hfpos) (pow_pos hr _) ha1 hlog n
  have hconv : walkHeatNormSq (f * p^n) = walkInner f (f * p ^ (2*n)) := by
    rw [← walkInner_self, walkInner_mul_right _ _ _ (hsym n), mul_assoc, ← pow_add, two_mul]
  have hupper := walkInner_pow_bound hf n (hsym n)
  rw [hconv] at hgeom
  have hcard : 0 < (f.coeff.support.card : ℝ) := by
    by_contra! hn
    have hzc : f.coeff.support.card = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hn)
    rw [walkHeatNormSq, Finsupp.sum, Finset.card_eq_zero.mp hzc, Finset.sum_empty] at hfpos
    exact lt_irrefl _ hfpos
  apply (div_le_iff₀ hcard).2
  apply le_of_mul_le_mul_left _ hfpos
  calc
    _ = walkHeatNormSq f * r ^ (2*n) := by ring
    _ ≤ _ := hgeom
    _ ≤ (p ^ (2*n)).coeff 1 * ((f.coeff.support.card : ℝ) * walkHeatNormSq f) := hupper
    _ = _ := by ring

end

end MO303786

end

/- LampHeatLower.lean -/
section

namespace MO303786

open scoped Classical BigOperators

theorem heatTentInterval_card (R : ℕ) :
    (heatTentInterval R).card = 4*R+1 := by
  rw [heatTentInterval, Int.card_Icc]
  omega

/-- Number of lattice points in the full tape and head box. -/
noncomputable def lampBoxVolume (D : Set ℤ) (R : ℕ) : ℕ :=
  let M := lampBoxWidth D R
  (4*R+1) * (2*M+1)^(4*R+1) * (2*M^2+1)^(boxPairs D R).card

theorem lampBoxTest_support_card_le (D : Set ℤ) (R : ℕ) :
    (lampBoxTest D R (lampBoxWidth D R)).coeff.support.card ≤ lampBoxVolume D R := by
  calc
    _ ≤ (lampBoxRegion D R (tapeBox D R (lampBoxWidth D R))).card :=
      Finset.card_le_card (lampBoxTest_support_subset D R (lampBoxWidth D R))
    _ = _ := by
      rw [lampBoxRegion_card, tapeBox_card, heatTentInterval_card]
      unfold lampBoxVolume
      ring

theorem lampBoxTest_norm_pos (D : Set ℤ) (R M : ℕ) (hR : 0 < R) :
    0 < walkHeatNormSq (lampBoxTest D R M) := by
  change 0 < ∑ x ∈ (lampBoxTest D R M).coeff.support, ((lampBoxTest D R M).coeff x)^2
  rw [lampBoxTest_sqSum]
  apply mul_pos
  · have hbox : (tapeBox D R M).Nonempty := by
      refine ⟨1, mem_tapeRectangle_iff.mpr ⟨by simp, by simp, by simp, by simp⟩⟩
    exact_mod_cast hbox.card_pos
  · have hr : (0 : ℝ) < R := by exact_mod_cast hR
    exact (pow_pos hr 3).trans_le (heatTent_sq_sum_ge R)

theorem lampBoxTest_rayleigh (D : Set ℤ) (R : ℕ) (hR : 0 < R) :
    let f := lampBoxTest D R (lampBoxWidth D R)
    (1 - 1 / (R : ℝ)^2) * walkHeatNormSq f ≤
      walkInner f (f * lazyWalk ℝ (positionStep D) (lampStep D)) := by
  let M := lampBoxWidth D R
  let f := lampBoxTest D R M
  let a := ∑ x ∈ f.coeff.support, (f.coeff x)^2
  let S := ∑ s ∈ heatTentInterval R, (heatTent R s)^2
  change (1 - 1 / (R : ℝ)^2) * a ≤
    ∑ x ∈ f.coeff.support, f.coeff x * (f * lazyWalk ℝ (positionStep D) (lampStep D)).coeff x
  rw [lazyWalk_rayleigh_eq]
  have ha : a = (tapeBox D R M).card * S := lampBoxTest_sqSum D R M
  have hp := heatTent_correlation_ge R hR
  have hp' := mul_le_mul_of_nonneg_left hp
    (show (0 : ℝ) ≤ (tapeBox D R M).card from Nat.cast_nonneg _)
  have hpc : walkCorrelation f (positionStep D) =
      (tapeBox D R M).card * ∑ s ∈ heatTentInterval R, heatTent R s * heatTent R (s+1) :=
    lampBoxTest_position_correlation D R M
  have hpos : (1 - 3 / (R : ℝ)^2) * a ≤ walkCorrelation f (positionStep D) := by
    rw [ha, hpc]
    calc
      _ = (tapeBox D R M).card * ((1 - 3 / (R : ℝ)^2) * S) := by ring
      _ ≤ _ := hp'
  have hcore : (1 - 1 / (R : ℝ)^2) * (tapeBox D R M).card ≤ (tapeCore D R M).card :=
    lampBox_core_card_ratio D R hR
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hlamp : (1 - 1 / (R : ℝ)^2) * a ≤ walkCorrelation f (lampStep D) := by
    rw [ha, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hcore hS).trans
      (lampBoxTest_lamp_correlation D R M (lampBoxWidth_pos D R))
  change _ ≤ (1/2)*a + (1/4)*(walkCorrelation f (positionStep D) + walkCorrelation f (lampStep D))
  linear_combination (1/4)*hpos + (1/4)*hlamp

set_option maxHeartbeats 450000 in
/-- A return probability lower bound from the box volume and its tent profile. -/
theorem lamp_heat_lower (D : Set ℤ) (R : ℕ) (hR : 2 ≤ R) (n : ℕ) :
    Real.exp (-4 * (1 / (R : ℝ)^2) * n) / (lampBoxVolume D R : ℝ) ≤
      (lazyWalk ℝ (positionStep D) (lampStep D) ^ (2*n)).coeff 1 := by
  let f := lampBoxTest D R (lampBoxWidth D R)
  let p := lazyWalk ℝ (positionStep D) (lampStep D)
  let δ := 1 / (R : ℝ)^2
  have hr : 0 < R := lt_of_lt_of_le (by decide) hR
  have hr' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hrsq : (2 : ℝ) ≤ (R : ℝ)^2 := by nlinarith
  have hδ : 0 ≤ δ := by positivity
  have hδ' : δ ≤ 1/2 := by
    change 1 / (R : ℝ)^2 ≤ 1/2
    rw [div_le_div_iff₀ (by positivity) (by norm_num : 0 < (2 : ℝ))]
    linarith
  have hray : 0 < 1 - δ := by linarith
  have hnorm : 0 < walkHeatNormSq f := lampBoxTest_norm_pos D R _ hr
  have hnonempty : f.coeff.support.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have hbad : walkHeatNormSq f = 0 := by
      change (∑ x ∈ f.coeff.support, (f.coeff x)^2) = 0
      rw [he, Finset.sum_empty]
    linarith
  have hcard := lampBoxTest_support_card_le D R
  have hcardR : (f.coeff.support.card : ℝ) ≤ (lampBoxVolume D R : ℝ) := by exact_mod_cast hcard
  have hsupp : (0 : ℝ) < f.coeff.support.card := by exact_mod_cast hnonempty.card_pos
  have hfnon (x : LampGroup D) : 0 ≤ f.coeff x := by
    change 0 ≤ (lampBoxTest D R (lampBoxWidth D R)).coeff x
    rw [lampBoxTest_coeff]
    exact lampBoxTestValue_nonneg D R _ x
  have hsym (m : ℕ) (x : LampGroup D) : (p^m).coeff x⁻¹ = (p^m).coeff x :=
    lazyWalk_pow_symm (positionStep D) (lampStep D) x m
  have hmain := group_heat_lower (f := f) (p := p) hray hfnon hnorm hsym
    (lampBoxTest_rayleigh D R hr) n
  change Real.exp (-4 * δ * n) / (lampBoxVolume D R : ℝ) ≤ (p ^ (2*n)).coeff 1
  calc
    _ ≤ (1 - δ)^(2*n) / (lampBoxVolume D R : ℝ) :=
      div_le_div_of_nonneg_right (exp_neg_four_mul_le_even_pow hδ hδ' n) (hsupp.le.trans hcardR)
    _ ≤ (1 - δ)^(2*n) / (f.coeff.support.card : ℝ) :=
      div_le_div_of_nonneg_left (pow_nonneg hray.le _) hsupp hcardR
    _ ≤ _ := hmain

end MO303786

end

/- LampVolume.lean -/
section

namespace MO303786

open scoped Classical

private theorem boxPairs_card_le_area (D : Set ℤ) (R : ℕ) :
    (boxPairs D R).card ≤ (4*R+1)^2 := by
  simpa [boxPairs, Finset.card_product, heatTentInterval_card, pow_two] using
    (Finset.card_filter_le (s := heatTentInterval R ×ˢ heatTentInterval R) (Allowed D))

theorem lampBoxWidth_le (D : Set ℤ) (R : ℕ) (hR : 1 ≤ R) : lampBoxWidth D R ≤ 32*R^4 := by
  have hhead : 4*R+1 ≤ 5*R := by omega
  have hpair := (boxPairs_card_le_area D R).trans (Nat.pow_le_pow_left hhead 2)
  have hRpow : R ≤ R^2 := by nlinarith [Nat.mul_le_mul_left R hR]
  have hRpow₁ : 1 ≤ R^2 := hR.trans hRpow
  have hindex : Fintype.card (BoxIndex D R) + 1 ≤ 31 * R^2 := by
    simp only [BoxIndex, Fintype.card_sum, Fintype.card_coe, heatTentInterval_card]
    nlinarith
  unfold lampBoxWidth
  calc
    _ ≤ R^2 * (31 * R^2) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hindex) _
    _ = 31*R^4+1 := by ring
    _ ≤ _ := by
      have : 1 ≤ R^4 := by simpa using Nat.pow_le_pow_left hR 4
      omega

private theorem lampBoxWidth_squareFactor_le (D : Set ℤ) (R : ℕ) (hR : 1 ≤ R) :
    2 * (lampBoxWidth D R)^2 + 1 ≤ (2*R)^12 := by
  have hM := Nat.pow_le_pow_left (lampBoxWidth_le D R hR) 2
  have hRpos : 0 < R := by omega
  have hR8 : 1 ≤ R^8 := by simpa using Nat.pow_le_pow_left hR 8
  have hRpow : R^8 ≤ R^12 := Nat.pow_le_pow_right hRpos (by decide)
  calc
    _ ≤ 2*(32*R^4)^2+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hM) _
    _ = 2048 * R^8 + 1 := by ring
    _ ≤ 2049 * R^8 := by omega
    _ ≤ 4096 * R^12 := (Nat.mul_le_mul_left 2049 hRpow).trans
      (Nat.mul_le_mul_right _ (by decide))
    _ = _ := by ring

/-- Polynomial widths and the exact number of pair coordinates bound the box volume. -/
theorem lampBoxVolume_le (D : Set ℤ) (R : ℕ) (hR : 1 ≤ R) :
    lampBoxVolume D R ≤ (2*R)^(12*(4*R + (boxPairs D R).card + 2)) := by
  let M := lampBoxWidth D R
  let c := (boxPairs D R).card
  let B := (2*R)^12
  change (4*R+1)*(2*M+1)^(4*R+1)*(2*M^2+1)^c ≤ (2*R)^(12*(4*R+c+2))
  have hM := lampBoxWidth_pos D R
  have hp : M ≤ M^2 := by nlinarith [Nat.mul_le_mul_left M (show 1 ≤ M from hM)]
  have hcentral : 2*M^2+1 ≤ B := lampBoxWidth_squareFactor_le D R hR
  have hlamp : 2*M+1 ≤ B := (by omega : 2*M+1 ≤ 2*M^2+1).trans hcentral
  have hhead : 4*R+1 ≤ B := by
    have hRpow : R ≤ R^12 := by
      simpa using Nat.pow_le_pow_right (show 0 < R by omega) (show 1 ≤ (12 : ℕ) by decide)
    dsimp [B]
    rw [mul_pow]
    norm_num
    omega
  calc
    _ ≤ B * B^(4*R+1) * B^c := Nat.mul_le_mul
      (Nat.mul_le_mul hhead (Nat.pow_le_pow_left hlamp _)) (Nat.pow_le_pow_left hcentral _)
    _ = (2*R)^(12*(4*R+c+2)) := by
      change ((2*R)^12) * ((2*R)^12)^(4*R+1) * ((2*R)^12)^c = _
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring

theorem lamp_heat_lower_exp (D : Set ℤ) (R : ℕ) (hR : 2 ≤ R) (n : ℕ) :
    Real.exp (-4 * (1 / (R : ℝ)^2) * n -
      12 * (4 * (R : ℝ) + (boxPairs D R).card + 2) * Real.log (2*R)) ≤
      (lazyWalk ℝ (positionStep D) (lampStep D) ^ (2*n)).coeff 1 := by
  let k := 12*(4*R + (boxPairs D R).card + 2)
  have hk : (k : ℝ) = 12 * (4*(R : ℝ) + (boxPairs D R).card + 2) := by
    push_cast [k]
    rfl
  have hB : (0 : ℝ) < 2*(R : ℝ) := mul_pos (by norm_num) (by exact_mod_cast (show 0 < R by omega))
  have hv : (lampBoxVolume D R : ℝ) ≤ (2*(R : ℝ))^k := by
    exact_mod_cast lampBoxVolume_le D R (by omega)
  have hvpos : (0 : ℝ) < lampBoxVolume D R := by
    unfold lampBoxVolume
    positivity
  apply le_trans _ (lamp_heat_lower D R hR n)
  rw [← hk, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hB]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hvpos hv

end MO303786

end

/- ConvolutionAlgebra.lean -/
section

namespace MO303786

open scoped BigOperators
open MonoidAlgebra
open OMA.S_mo_303786 (adj)

noncomputable section

abbrev Cyclic := Multiplicative ℤ

abbrev GA (G : Type*) := MonoidAlgebra ℂ G

abbrev productGroup (A B : Type*) := A × B × Cyclic

def liftLeft {A B : Type*} [Monoid A] [Monoid B] : GA A →ₐ[ℂ] GA (A × B) :=
  mapDomainAlgHom ℂ ℂ (MonoidHom.inl A B)

def liftRight {A B : Type*} [Monoid A] [Monoid B] : GA B →ₐ[ℂ] GA (A × B) :=
  mapDomainAlgHom ℂ ℂ (MonoidHom.inr A B)

abbrev liftFirst {A B : Type*} [Monoid A] [Monoid B] : GA A →ₐ[ℂ] GA (productGroup A B) :=
  liftLeft

abbrev liftSecond {A B : Type*} [Monoid A] [Monoid B] : GA B →ₐ[ℂ] GA (productGroup A B) :=
  liftRight.comp liftLeft

abbrev liftThird {A B : Type*} [Monoid A] [Monoid B] : GA Cyclic →ₐ[ℂ] GA (productGroup A B) :=
  liftRight.comp liftRight

@[simp] theorem liftLeft_of {A B : Type*} [Monoid A] [Monoid B] (a : A) :
    (liftLeft (B := B)) (of ℂ A a) = of ℂ (A × B) (a, 1) := by
  simp [liftLeft,MonoidAlgebra.of]

@[simp] theorem liftRight_of {A B : Type*} [Monoid A] [Monoid B] (b : B) :
    (liftRight (A := A)) (of ℂ B b) = of ℂ (A × B) (1,b) := by
  simp [liftRight,MonoidAlgebra.of]

theorem coeff_liftLeft_mul_liftRight {A B : Type*} [Monoid A] [Monoid B]
    (p : GA A) (q : GA B) (a : A) (b : B) :
    (liftLeft p * liftRight q).coeff (a,b) = p.coeff a * q.coeff b := by
  classical
  induction p using MonoidAlgebra.induction_on with
  | of x =>
    induction q using MonoidAlgebra.induction_on with
    | of y =>
      simp only [liftLeft_of,liftRight_of,← map_mul]
      rw [show (x,(1 : B)) * ((1 : A), y) = (x,y) by simp]
      change (MonoidAlgebra.single (x,y) (1 : ℂ)).coeff (a,b) =
        (MonoidAlgebra.single x (1 : ℂ)).coeff a * (MonoidAlgebra.single y (1 : ℂ)).coeff b
      simp only [coeff_single, Finsupp.single_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
    | add q r hq hr =>
      simp only [map_add, mul_add, coeff_add, Finsupp.add_apply, hq, hr]
    | smul c q hq =>
      rw [map_smul, Algebra.mul_smul_comm]
      simp only [coeff_smul, Finsupp.smul_apply, smul_eq_mul, hq]
      ring
  | add p r hp hr =>
    simp [add_mul, hp, hr]
  | smul c p hp =>
    simp [Algebra.smul_mul_assoc, hp, smul_eq_mul, mul_assoc]

theorem coeff_product_lifts {A B : Type*} [Monoid A] [Monoid B]
    (p : GA A) (q : GA B) (h : GA Cyclic) (a : A) (b : B) (j : Cyclic) :
    (liftFirst p * liftSecond q * liftThird h).coeff (a,b,j) =
      p.coeff a * q.coeff b * h.coeff j := by
  rw [mul_assoc]
  change (liftLeft p * (liftRight (liftLeft q) * liftRight (liftRight h)) :
    GA (productGroup A B)).coeff (a,b,j) = _
  rw [← map_mul, coeff_liftLeft_mul_liftRight, coeff_liftLeft_mul_liftRight, mul_assoc]

theorem commute_pair_lifts {A B : Type*} [Monoid A] [Monoid B]
    (p : GA A) (q : GA B) : Commute (liftLeft p) (liftRight q) := by
  induction p using MonoidAlgebra.induction_on with
  | of a =>
    induction q using MonoidAlgebra.induction_on with
    | of b =>
      rw [liftLeft_of, liftRight_of]
      exact (show Commute (a,(1 : B)) ((1 : A),b) by simp [Commute,SemiconjBy]).map (of ℂ (A × B))
    | add q r hq hr => simpa only [map_add] using hq.add_right hr
    | smul c q hq =>
      rw [map_smul]
      exact hq.smul_right c
  | add p r hp hr => simpa only [map_add] using hp.add_left hr
  | smul c p hp =>
    rw [map_smul]
    exact hp.smul_left c

theorem commute_first_second {A B : Type*} [Monoid A] [Monoid B]
    (p : GA A) (q : GA B) : Commute (liftFirst p) (liftSecond q) :=
  commute_pair_lifts _ _

theorem commute_first_third {A B : Type*} [Monoid A] [Monoid B]
    (p : GA A) (h : GA Cyclic) : Commute (liftFirst (B := B) p) (liftThird h) :=
  commute_pair_lifts _ _

theorem commute_second_third {A B : Type*} [Monoid A] [Monoid B]
    (q : GA B) (h : GA Cyclic) : Commute (liftSecond (A := A) q) (liftThird h) :=
  (commute_pair_lifts q h).map (liftRight (A := A))

theorem adj_coeff {G : Type} [Group G] (x : GA G) (g : G) :
    (adj x).coeff g = star (x.coeff g⁻¹) := by
  classical
  simp only [adj, coeff_ofCoeff, Finsupp.mapRange_apply]
  have h := Finsupp.mapDomain_apply (f := (fun g : G => g⁻¹)) inv_injective x.coeff g⁻¹
  rw [inv_inv] at h
  rw [h]

theorem adj_add {G : Type} [Group G] (x y : GA G) : adj (x+y) = adj x + adj y := by
  ext g
  simp [adj_coeff]

theorem adj_smul {G : Type} [Group G] (c : ℂ) (x : GA G) : adj (c • x) = star c • adj x := by
  ext g
  simp [adj_coeff, smul_eq_mul, star_mul, mul_comm]

@[simp] theorem adj_of {G : Type} [Group G] (g : G) :
    adj (of ℂ G g) = of ℂ G g⁻¹ := by
  classical
  unfold adj of
  simp

@[simp] theorem adj_one {G : Type} [Group G] : adj (1 : GA G) = 1 := by
  simpa only [inv_one, map_one] using adj_of (1 : G)

theorem adj_sub {G : Type} [Group G] (x y : GA G) : adj (x-y) = adj x - adj y := by
  ext g
  simp [adj_coeff]

theorem adj_mul {G : Type} [Group G] (x y : GA G) : adj (x*y) = adj y * adj x := by
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    induction y using MonoidAlgebra.induction_on with
    | of b => rw [← map_mul, adj_of, adj_of, adj_of, mul_inv_rev, map_mul]
    | add y z hy hz => simp only [mul_add, add_mul, adj_add, hy, hz]
    | smul c y hy => simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, adj_smul, hy]
  | add x z hx hz => simp [mul_add, add_mul, adj_add, hx, hz]
  | smul c x hx => simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, adj_smul, hx]

theorem adj_liftLeft {A B : Type} [Group A] [Group B] (x : GA A) :
    adj (liftLeft (B := B) x) = liftLeft (adj x) := by
  induction x using MonoidAlgebra.induction_on with
  | of a => simp only [liftLeft_of, adj_of, Prod.inv_mk, inv_one]
  | add x y hx hy => simp only [map_add, adj_add, hx, hy]
  | smul c x hx => simp [adj_smul, hx]

theorem adj_liftRight {A B : Type} [Group A] [Group B] (x : GA B) :
    adj (liftRight (A := A) x) = liftRight (adj x) := by
  induction x using MonoidAlgebra.induction_on with
  | of a => simp only [liftRight_of, adj_of, Prod.inv_mk, inv_one]
  | add x y hx hy => simp only [map_add, adj_add, hx, hy]
  | smul c x hx => simp [adj_smul, hx]

def monomial (j : ℤ) : GA Cyclic := of ℂ Cyclic (Multiplicative.ofAdd j)

@[simp] theorem monomial_zero : monomial 0 = 1 := map_one (of ℂ Cyclic)

theorem monomial_mul (j k : ℤ) : monomial j * monomial k = monomial (j+k) :=
  (map_mul (of ℂ Cyclic) _ _).symm

@[simp] theorem adj_monomial (j : ℤ) : adj (monomial j) = monomial (-j) := adj_of _

noncomputable def cosineWeight : GA Cyclic :=
  (1/4 : ℂ) • ((1 + monomial 1) * (1 + monomial (-1)))

noncomputable def sineWeight : GA Cyclic :=
  (1/4 : ℂ) • ((1 - monomial 1) * (1 - monomial (-1)))

noncomputable def alpha {A B : Type} [Monoid A] [Monoid B] (P : GA A) (Q : GA B) :
    GA (productGroup A B) :=
  (1/2 : ℂ) • ((1 + liftThird (monomial 1)) * liftFirst P +
    (1 - liftThird (monomial 1)) * liftSecond Q)

end

end MO303786

end

/- AlphaSupport.lean -/
section

namespace MO303786

open scoped BigOperators
open MonoidAlgebra
noncomputable section

theorem alpha_coeff {A B : Type} [Group A] [Group B] (P : GA A) (Q : GA B)
    (a : A) (b : B) (j : Cyclic) :
    (alpha P Q).coeff (a,b,j) =
      (1/2 : ℂ) * ((P.coeff a * (1 : GA B).coeff b * (1+monomial 1).coeff j) +
        ((1 : GA A).coeff a * Q.coeff b * (1-monomial 1).coeff j)) := by
  rw [alpha]
  rw [show ((1 : GA (productGroup A B))+liftThird (monomial 1)) = liftThird (1+monomial 1) by
    rw [map_add, map_one],
    show ((1 : GA (productGroup A B))-liftThird (monomial 1)) = liftThird (1-monomial 1) by
    rw [map_sub, map_one],
    (commute_first_third P (1+monomial 1)).symm.eq, (commute_second_third Q (1-monomial 1)).symm.eq]
  have hx := coeff_product_lifts P (1 : GA B) (1+monomial 1) a b j
  have hy := coeff_product_lifts (1 : GA A) Q (1-monomial 1) a b j
  simp only [map_one, mul_one] at hx
  simp only [map_one, one_mul] at hy
  simp only [coeff_add, coeff_smul, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul, hx, hy]

theorem alpha_support_card {A B : Type} [Group A] [Group B] (P : GA A) (Q : GA B)
    {a : A} (ha : a ≠ 1) (hcoeff : P.coeff a ≠ 0) :
    2 ≤ (alpha P Q).coeff.support.card := by
  classical
  have hz : (1 : Cyclic) ≠ Multiplicative.ofAdd (1 : ℤ) := by decide
  have hA : (1 : GA A).coeff a = 0 := by
    change (Finsupp.single (1 : A) (1 : ℂ)) a = 0
    exact Finsupp.single_eq_of_ne ha
  have hB : (1 : GA B).coeff 1 = 1 := by
    change (Finsupp.single (1 : B) (1 : ℂ)) 1 = 1
    exact Finsupp.single_eq_same
  have hj₀ : (1+monomial 1).coeff 1 = 1 := by
    rw [coeff_add, Finsupp.add_apply]
    change (Finsupp.single (1 : Cyclic) (1 : ℂ)) 1 +
      (Finsupp.single (Multiplicative.ofAdd (1:ℤ)) (1:ℂ)) 1 = 1
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hz, add_zero]
  have hj₁ : (1+monomial 1).coeff (Multiplicative.ofAdd 1) = 1 := by
    rw [coeff_add, Finsupp.add_apply]
    change (Finsupp.single (1 : Cyclic) (1 : ℂ)) (Multiplicative.ofAdd 1) +
      (Finsupp.single (Multiplicative.ofAdd (1:ℤ)) (1:ℂ)) (Multiplicative.ofAdd 1) = 1
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hz.symm, zero_add]
  have hs (j : Cyclic) (hj : (1+monomial 1).coeff j = 1) :
      (a,(1:B),j) ∈ (alpha P Q).coeff.support := by
    rw [Finsupp.mem_support_iff, alpha_coeff, hA, hB, hj, zero_mul, zero_mul, add_zero, mul_one, mul_one]
    exact mul_ne_zero (by norm_num) hcoeff
  have hsub : {(a,(1:B),(1:Cyclic)),(a,(1:B),Multiplicative.ofAdd (1:ℤ))} ⊆
      (alpha P Q).coeff.support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hs 1 hj₀
    · exact hs (Multiplicative.ofAdd 1) hj₁
  have hh := Finset.card_le_card hsub
  simpa [hz] using hh

end

end MO303786

end

/- BetaIdentity.lean -/
section

namespace MO303786

open scoped BigOperators
open MonoidAlgebra
open OMA.S_mo_303786 (adj)
noncomputable section

private theorem gather_factors {R : Type*} [Monoid R] (p a b q : R)
    (h : Commute (a*b) q) : (p*a)*(b*q) = (p*q)*(a*b) := by
  rw [← mul_assoc, mul_assoc p a b, mul_assoc p (a*b) q, h.eq, ← mul_assoc]

private theorem expand_scalar_block {R : Type*} [Ring R] (p q z w : R)
    (hpq : Commute p q) (hpz : Commute p z) (hpw : Commute p w)
    (hqz : Commute q z) (hqw : Commute q w) (hwz : w*z=1) (hzw : Commute w z) :
    (p*(1+w)+q*(1-w))*((1+z)*p+(1-z)*q) =
      p^2*((1+z)*(1+w)) + q^2*((1-z)*(1-w)) := by
  rw [add_mul, mul_add (p*(1+w)), mul_add (q*(1-w)),
    gather_factors p (1+w) (1+z) p ((Commute.one_right p |>.add_right hpw).mul_right
      (Commute.one_right p |>.add_right hpz)).symm,
    gather_factors p (1+w) (1-z) q ((Commute.one_right q |>.add_right hqw).mul_right
      (Commute.one_right q |>.sub_right hqz)).symm,
    gather_factors q (1-w) (1+z) p ((Commute.one_right p |>.sub_right hpw).mul_right
      (Commute.one_right p |>.add_right hpz)).symm,
    gather_factors q (1-w) (1-z) q ((Commute.one_right q |>.sub_right hqw).mul_right
      (Commute.one_right q |>.sub_right hqz)).symm, ← hpq.eq]
  have hcross : (1+w)*(1-z)+(1-w)*(1+z) = 0 := by
    calc
      _ = (1-w*z)+(1-w*z) := by noncomm_ring
      _ = 0 := by rw [hwz]; simp
  rw [← pow_two, ← pow_two, (Commute.one_left (1+z) |>.add_left
      (Commute.one_right w |>.add_right hzw)).eq,
    (Commute.one_left (1-z) |>.sub_left (Commute.one_right w |>.sub_right hzw)).eq]
  calc
    _ = p^2*((1+z)*(1+w)) + q^2*((1-z)*(1-w)) +
        p*q*((1+w)*(1-z)+(1-w)*(1+z)) := by noncomm_ring
    _ = _ := by rw [hcross, mul_zero, add_zero]

theorem beta_identity {A B : Type} [Group A] [Group B] (P : GA A) (Q : GA B)
    (hp : adj P = P) (hq : adj Q = Q) :
    adj (alpha P Q) * alpha P Q =
      liftFirst (P^2) * liftThird cosineWeight + liftSecond (Q^2) * liftThird sineWeight := by
  have hlp : adj (liftFirst (B := B) P) = liftFirst P := by
    rw [liftFirst, adj_liftLeft, hp]
  have hlq : adj (liftSecond (A := A) Q) = liftSecond Q := by
    simp only [liftSecond, AlgHom.comp_apply, adj_liftRight, adj_liftLeft, hq]
  have hlz : adj (liftThird (A := A) (B := B) (monomial 1)) = liftThird (monomial (-1)) := by
    simp only [liftThird, AlgHom.comp_apply, adj_liftRight, adj_monomial]
  have hzw : Commute (liftThird (A := A) (B := B) (monomial (-1))) (liftThird (monomial 1)) :=
    (Commute.all _ _).map _
  have hwz : liftThird (A := A) (B := B) (monomial (-1)) * liftThird (monomial 1) = 1 := by
    rw [← map_mul, monomial_mul]
    norm_num
  rw [alpha, adj_smul, adj_add, adj_mul, adj_mul, adj_add, adj_sub, adj_one, hlp, hlq, hlz,
    show star (1/2 : ℂ) = 1/2 by norm_num, smul_mul_smul_comm]
  have hscalar : (1/2 : ℂ)*(1/2 : ℂ) = (1/4 : ℂ) := by norm_num
  rw [hscalar,
    expand_scalar_block _ _ _ _ (commute_first_second P Q)
      (commute_first_third P _) (commute_first_third P _)
      (commute_second_third Q _) (commute_second_third Q _) hwz hzw]
  simp only [cosineWeight, sineWeight, map_smul, map_mul, map_add, map_sub, map_one, map_pow,
    Algebra.mul_smul_comm, smul_add]

theorem beta_power_coeff {A B : Type} [Group A] [Group B] (P : GA A) (Q : GA B)
    (hp : adj P = P) (hq : adj Q = Q) (n : ℕ) (j : Cyclic) :
    ((adj (alpha P Q) * alpha P Q)^n).coeff (1,1,j) =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℂ) *
        ((P^(2*k)).coeff 1 * (Q^(2*(n-k))).coeff 1 *
          (cosineWeight^k*sineWeight^(n-k)).coeff j) := by
  rw [beta_identity P Q hp hq]
  have hcomm : Commute (liftFirst (B := B) (P^2) * liftThird cosineWeight)
      (liftSecond (A := A) (Q^2) * liftThird sineWeight) :=
    ((commute_first_second (P^2) (Q^2)).mul_right (commute_first_third (P^2) sineWeight)).mul_left
      (((commute_second_third (Q^2) cosineWeight).symm).mul_right ((Commute.all _ _).map _))
  rw [hcomm.add_pow]
  simp only [coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [(commute_first_third (P^2) cosineWeight).mul_pow,
    (commute_second_third (Q^2) sineWeight).mul_pow, ← map_pow, ← map_pow, ← map_pow, ← map_pow,
    ← pow_mul, ← pow_mul]
  have hg :
      (liftFirst (B := B) (P^(2*k)) * liftThird (cosineWeight^k)) *
          (liftSecond (Q^(2*(n-k))) * liftThird (sineWeight^(n-k))) =
        liftFirst (P^(2*k)) * liftSecond (Q^(2*(n-k))) *
          liftThird (cosineWeight^k*sineWeight^(n-k)) := by
    have hc := commute_second_third (A := A) (Q^(2*(n-k))) (cosineWeight^k)
    have hs := commute_second_third (A := A) (Q^(2*(n-k))) (sineWeight^(n-k))
    rw [hs.eq, gather_factors _ _ _ _ (hc.mul_right hs).symm, ← map_mul]
  rw [hg, ← map_natCast (algebraMap ℂ _), ← Algebra.commutes, ← Algebra.smul_def]
  simp only [coeff_smul, Finsupp.smul_apply, coeff_product_lifts, smul_eq_mul]

end

end MO303786

end

/- CyclicMoments.lean -/
section

namespace MO303786

open MonoidAlgebra
noncomputable section

def euler (f : GA Cyclic) : GA Cyclic :=
  Finsupp.lsum ℂ
    (fun j => LinearMap.toSpanSingleton ℂ (GA Cyclic) ((j.toAdd : ℂ) • of ℂ Cyclic j))
    f.coeff

@[simp] theorem euler_of (j : Cyclic) : euler (of ℂ Cyclic j) = (j.toAdd : ℂ) • of ℂ Cyclic j := by
  simp [euler, of]

@[simp] theorem euler_monomial (j : ℤ) : euler (monomial j) = (j : ℂ) • monomial j := euler_of _

@[simp] theorem euler_one : euler 1 = 0 := by
  simpa [monomial_zero] using euler_monomial 0

@[simp] theorem euler_add (f g : GA Cyclic) : euler (f+g) = euler f + euler g := by
  unfold euler
  rw [coeff_add, map_add]

@[simp] theorem euler_smul (c : ℂ) (f : GA Cyclic) : euler (c • f) = c • euler f := by simp [euler]

@[simp] theorem euler_sub (f g : GA Cyclic) : euler (f-g) = euler f - euler g := by
  unfold euler
  rw [coeff_sub, map_sub]

theorem euler_mul (f g : GA Cyclic) : euler (f*g) = euler f * g + f * euler g := by
  induction f using MonoidAlgebra.induction_on with
  | of a =>
    induction g using MonoidAlgebra.induction_on with
    | of b =>
      rw [← map_mul, euler_of, euler_of, euler_of, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        ← add_smul, ← map_mul]
      change (((a.toAdd+b.toAdd : ℤ) : ℂ) • of ℂ Cyclic (a*b)) =
        (a.toAdd + (b.toAdd : ℂ)) • of ℂ Cyclic (a*b)
      rw [Int.cast_add]
    | add y z hy hz =>
      simp only [mul_add, euler_add, hy, hz]
      abel
    | smul c y hy =>
      simp only [Algebra.mul_smul_comm, euler_smul, hy, smul_add]
  | add x y hx hy =>
    simp only [add_mul, euler_add, hx, hy]
    abel
  | smul c x hx =>
    simp only [Algebra.smul_mul_assoc,euler_smul,hx,smul_add]

theorem coeff_euler_zero (f : GA Cyclic) : (euler f).coeff 1 = 0 := by
  induction f using MonoidAlgebra.induction_on with
  | of j =>
    rw [euler_of]
    simp only [coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases h : j = 1
    · subst j
      norm_num
    · rw [show (of ℂ Cyclic j).coeff 1 = 0 by exact Finsupp.single_eq_of_ne (Ne.symm h)]
      simp
  | add f g hf hg => simp only [euler_add,coeff_add,Finsupp.add_apply,hf,hg,add_zero]
  | smul c f hf => simp only [euler_smul,coeff_smul,Finsupp.smul_apply,hf,smul_zero]

def oddWeight : GA Cyclic := (1/4 : ℂ) • (monomial 1 - monomial (-1))

theorem monomial_one_mul_neg : monomial 1 * monomial (-1) = 1 := by
  rw [monomial_mul]
  norm_num

theorem cosineWeight_expanded : cosineWeight =
    (1/4 : ℂ) • (2 + monomial 1 + monomial (-1)) := by
  unfold cosineWeight
  congr 1
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, monomial_one_mul_neg]
  ring

theorem sineWeight_expanded : sineWeight =
    (1/4 : ℂ) • (2 - monomial 1 - monomial (-1)) := by
  unfold sineWeight
  congr 1
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, monomial_one_mul_neg]
  ring

theorem cosine_add_sine : cosineWeight + sineWeight = 1 := by
  rw [cosineWeight_expanded, sineWeight_expanded, ← smul_add]
  rw [show (2 + monomial 1 + monomial (-1) + (2 - monomial 1 - monomial (-1))) =
      (4 : ℂ) • (1 : GA Cyclic) by simp only [Algebra.smul_def,map_ofNat,mul_one]; ring,
    smul_smul]
  norm_num

theorem cosine_sub_sine : cosineWeight - sineWeight =
    (1/2 : ℂ) • (monomial 1 + monomial (-1)) := by
  rw [cosineWeight_expanded, sineWeight_expanded, ← smul_sub]
  rw [show (2 + monomial 1 + monomial (-1) - (2 - monomial 1 - monomial (-1))) =
      (2 : ℂ) • (monomial 1 + monomial (-1)) by simp only [Algebra.smul_def,map_ofNat]; ring,
    smul_smul]
  norm_num

theorem oddWeight_sq : oddWeight^2 = -(cosineWeight*sineWeight) := by
  rw [oddWeight,cosineWeight_expanded,sineWeight_expanded]
  simp only [Algebra.smul_def]
  rw [eq_neg_iff_add_eq_zero]
  calc
    _ = (1 - monomial 1 * monomial (-1)) * ((algebraMap ℂ (GA Cyclic)) (1/4))^2 * 4 := by ring
    _ = 0 := by rw [monomial_one_mul_neg]; ring

private theorem euler_two : euler (2 : GA Cyclic) = 0 := by
  rw [show (2 : GA Cyclic) = 1+1 by norm_num]
  simp only [euler_add, euler_one, add_zero]

@[simp] theorem euler_cosine : euler cosineWeight = oddWeight := by
  rw [cosineWeight_expanded, euler_smul, euler_add, euler_add]
  simp only [oddWeight, euler_two, zero_add, euler_monomial, Int.cast_one, Int.cast_neg, one_smul, 
    neg_smul, sub_eq_add_neg]

@[simp] theorem euler_sine : euler sineWeight = -oddWeight := by
  rw [sineWeight_expanded, euler_smul, euler_sub, euler_sub]
  simp only [oddWeight, euler_two, zero_sub, euler_monomial, Int.cast_one, Int.cast_neg, one_smul,
    neg_smul, ← smul_neg]
  congr 1
  abel

@[simp] theorem euler_odd : euler oddWeight = (1/2 : ℂ) • (cosineWeight - sineWeight) := by
  rw [oddWeight, cosine_sub_sine, euler_smul, euler_sub]
  simp only [euler_monomial, Int.cast_one, Int.cast_neg, one_smul, neg_smul, sub_neg_eq_add, smul_smul]
  norm_num

private theorem euler_pow_with_odd (u w : GA Cyclic)
    (h : oddWeight * euler u = u*w) (k : ℕ) :
    oddWeight * euler (u^k) = (k : ℂ) • (u^k*w) := by
  induction k with
  | zero => simp only [pow_zero, euler_one, mul_zero, Nat.cast_zero, zero_smul]
  | succ k ih =>
    rw [pow_succ, euler_mul]
    calc
      _ = (oddWeight * euler (u^k))*u + u^k*(oddWeight*euler u) := by ring
      _ = _ := by
        rw [ih, h]
        simp only [Nat.cast_succ, Algebra.smul_def, map_add, map_one]
        ring

private theorem euler_two_weights (k m : ℕ) :
    euler (oddWeight*(cosineWeight^k*sineWeight^m)) =
      ((m : ℂ)+1/2) • (cosineWeight^(k+1)*sineWeight^m) -
        ((k : ℂ)+1/2) • (cosineWeight^k*sineWeight^(m+1)) := by
  have hc : oddWeight * euler cosineWeight = cosineWeight * (-sineWeight) := by
    rw [euler_cosine, ← pow_two, oddWeight_sq, mul_neg]
  have hd : oddWeight * euler sineWeight = sineWeight * cosineWeight := by
    rw [euler_sine, mul_neg, ← pow_two, oddWeight_sq, neg_neg, mul_comm]
  rw [euler_mul, euler_odd, euler_mul]
  calc
    _ = ((1/2 : ℂ) • (cosineWeight-sineWeight))*(cosineWeight^k*sineWeight^m) +
        (oddWeight * euler (cosineWeight^k))*sineWeight^m +
        cosineWeight^k*(oddWeight * euler (sineWeight^m)) := by ring
    _ = _ := by
      rw [euler_pow_with_odd _ _ hc, euler_pow_with_odd _ _ hd, pow_succ, pow_succ]
      simp only [Algebra.smul_def, map_add]
      ring

def cyclicMass (k m : ℕ) : ℂ := (cosineWeight^k*sineWeight^m).coeff 1

private theorem cyclicMass_cross (k m : ℕ) :
    ((m : ℂ)+1/2) * cyclicMass (k+1) m = ((k : ℂ)+1/2) * cyclicMass k (m+1) := by
  have h := coeff_euler_zero (oddWeight*(cosineWeight^k*sineWeight^m))
  rw [euler_two_weights] at h
  simp only [coeff_sub, coeff_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at h
  exact sub_eq_zero.mp h

private theorem cyclicMass_add (k m : ℕ) :
    cyclicMass (k+1) m + cyclicMass k (m+1) = cyclicMass k m := by
  unfold cyclicMass
  rw [← Finsupp.add_apply, ← coeff_add, pow_succ, pow_succ]
  congr 2
  calc
    _ = (cosineWeight^k*sineWeight^m)*(cosineWeight+sineWeight) := by ring
    _ = _ := by rw [cosine_add_sine, mul_one]

theorem cyclicMass_step (k m : ℕ) :
    cyclicMass (k+1) m = ((k : ℂ)+1/2)/((k : ℂ)+(m : ℂ)+1)*cyclicMass k m ∧
    cyclicMass k (m+1) = ((m : ℂ)+1/2)/((k : ℂ)+(m : ℂ)+1)*cyclicMass k m := by
  have hd : (k : ℂ)+(m : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k+m)
  have ha := cyclicMass_add k m
  have hc := cyclicMass_cross k m
  constructor <;> rw [div_mul_eq_mul_div] <;> apply (eq_div_iff hd).2
  · linear_combination hc + ((k : ℂ)+1/2)*ha
  · linear_combination -hc + ((m : ℂ)+1/2)*ha

private def reflect : GA Cyclic →ₐ[ℂ] GA Cyclic :=
  mapDomainAlgHom ℂ ℂ invMonoidHom

@[simp] private theorem reflect_monomial (j : ℤ) : reflect (monomial j) = monomial (-j) := by
  simp [reflect, monomial, of]

private theorem reflect_coeff (f : GA Cyclic) (j : Cyclic) :
    (reflect f).coeff j = f.coeff j⁻¹ := by
  classical
  change Finsupp.mapDomain (fun j : Cyclic => j⁻¹) f.coeff j = _
  have h := Finsupp.mapDomain_apply (f := (fun j : Cyclic => j⁻¹)) inv_injective f.coeff j⁻¹
  rwa [inv_inv] at h

private theorem reflect_cosine : reflect cosineWeight = cosineWeight := by
  rw [cosineWeight_expanded]
  simp only [map_smul, map_add, map_ofNat, reflect_monomial, neg_neg]
  congr 1
  abel

private theorem reflect_sine : reflect sineWeight = sineWeight := by
  rw [sineWeight_expanded]
  simp only [map_smul, map_sub, map_ofNat, reflect_monomial, neg_neg]
  congr 1
  abel

private theorem coeff_monomial_mul_zero (j : ℤ) (f : GA Cyclic) :
    (monomial j * f).coeff 1 = f.coeff (Multiplicative.ofAdd (-j)) := by
  change (single (Multiplicative.ofAdd j) 1 * f).coeff 1 = _
  rw [coeff_single_mul_apply, one_mul, mul_one]
  rfl

def cyclicHarmonic (k m : ℕ) : ℂ :=
  (cosineWeight^k*sineWeight^m).coeff (Multiplicative.ofAdd 1)

theorem cyclicHarmonic_factor (k m : ℕ) :
    cyclicHarmonic k m = ((k : ℂ)-(m : ℂ))/((k : ℂ)+(m : ℂ)+1)*cyclicMass k m := by
  let f := cosineWeight^k*sineWeight^m
  have hr : reflect f = f := by simp only [f, map_mul, map_pow, reflect_cosine, reflect_sine]
  have hsymm : f.coeff (Multiplicative.ofAdd (-1)) = f.coeff (Multiplicative.ofAdd 1) := by
    change f.coeff ((Multiplicative.ofAdd (1 : ℤ))⁻¹) = _
    rw [← reflect_coeff, hr]
  have hmass : cyclicMass (k+1) m - cyclicMass k (m+1) = cyclicHarmonic k m := by
    unfold cyclicMass cyclicHarmonic
    rw [← Finsupp.sub_apply, ← coeff_sub, pow_succ, pow_succ]
    rw [show cosineWeight^k*cosineWeight*sineWeight^m -
        cosineWeight^k*(sineWeight^m*sineWeight) = (cosineWeight-sineWeight)*f by dsimp [f]; ring,
      cosine_sub_sine, Algebra.smul_mul_assoc, add_mul, coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      coeff_add, Finsupp.add_apply, coeff_monomial_mul_zero, coeff_monomial_mul_zero]
    change (1/2 : ℂ) * (f.coeff (Multiplicative.ofAdd (-1)) +
      f.coeff (Multiplicative.ofAdd 1)) = _
    rw [hsymm]
    ring
  rw [← hmass, (cyclicMass_step k m).1, (cyclicMass_step k m).2]
  ring

private def factorialMass (k m : ℕ) : ℂ :=
  ((2*k).factorial : ℂ)*((2*m).factorial : ℂ) /
    ((4:ℂ)^(k+m)*(k.factorial : ℂ)*(m.factorial : ℂ)*((k+m).factorial : ℂ))

private theorem factorialMass_left (k m : ℕ) :
    factorialMass (k+1) m = ((k : ℂ)+1/2)/((k : ℂ)+(m : ℂ)+1)*factorialMass k m := by
  unfold factorialMass
  rw [show 2*(k+1) = 2*k+1+1 by omega, show k+1+m = k+m+1 by omega,
    Nat.factorial_succ (2*k+1), Nat.factorial_succ (2*k), Nat.factorial_succ k,
    Nat.factorial_succ (k+m), pow_succ]
  push_cast
  field_simp [Nat.factorial_ne_zero]
  ring

private theorem factorialMass_symm (k m : ℕ) : factorialMass m k = factorialMass k m := by
  unfold factorialMass
  rw [Nat.add_comm m k]
  ring

theorem cyclicMass_factorial (k m : ℕ) : cyclicMass k m = factorialMass k m := by
  induction k with
  | zero =>
    induction m with
    | zero => norm_num [cyclicMass, factorialMass, MonoidAlgebra.one_def]
    | succ m ih =>
      rw [(cyclicMass_step 0 m).2, ih, ← factorialMass_symm 0 (m+1), factorialMass_left,
        factorialMass_symm m 0]
      ring
  | succ k ih => rw [(cyclicMass_step k m).1, ih, factorialMass_left]

theorem cyclicMass_choose (k m : ℕ) :
    ((k+m).choose k : ℂ) * cyclicMass k m =
      (4:ℂ)⁻¹^(k+m)*((2*k).choose k : ℂ)*((2*m).choose m : ℂ) := by
  have hbin (u v : ℕ) :
      ((u+v).choose u : ℂ)*(u.factorial : ℂ)*(v.factorial : ℂ) =
        ((u+v).factorial : ℂ) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial u v
    rw [← Nat.choose_symm_add (a := u) (b := v)] at h
    exact_mod_cast h
  have hk : ((2*k).choose k : ℂ)*(k.factorial : ℂ)*(k.factorial : ℂ) = ((2*k).factorial : ℂ) := by
    rw [show 2*k = k+k by omega]
    exact hbin k k
  have hm : ((2*m).choose m : ℂ)*(m.factorial : ℂ)*(m.factorial : ℂ) = ((2*m).factorial : ℂ) := by
    rw [show 2*m = m+m by omega]
    exact hbin m m
  rw [cyclicMass_factorial, factorialMass, ← hk, ← hm, ← hbin k m, inv_pow]
  have hchoose := Nat.choose_ne_zero (Nat.le_add_right k m)
  field_simp [Nat.factorial_ne_zero, hchoose]


end

end MO303786

end

/- BetaMoments.lean -/
section

namespace MO303786

open scoped BigOperators
open MonoidAlgebra
open OMA.S_mo_303786 (adj)
noncomputable section

def binomialMass (n k : ℕ) : ℂ :=
  (4:ℂ)⁻¹^n*((2*k).choose k : ℂ)*((2*(n-k)).choose (n-k) : ℂ)

theorem beta_zero_moment {A B : Type} [Group A] [Group B] (P : GA A) (Q : GA B)
    (hp : adj P = P) (hq : adj Q = Q) (n : ℕ) :
    ((adj (alpha P Q) * alpha P Q)^n).coeff (1,1,1) =
      ∑ k ∈ Finset.range (n+1), binomialMass n k *
        ((P^(2*k)).coeff 1 * (Q^(2*(n-k))).coeff 1) := by
  rw [beta_power_coeff P Q hp hq]
  apply Finset.sum_congr rfl
  intro k hk
  have h : k+(n-k)=n := Nat.add_sub_of_le (by simpa using hk : k≤n)
  have hm := cyclicMass_choose k (n-k)
  rw [h] at hm
  change (n.choose k : ℂ) * (_ * _ * cyclicMass k (n-k)) = _
  rw [show (n.choose k : ℂ)*(_*_ * cyclicMass k (n-k)) =
      ((n.choose k : ℂ)*cyclicMass k (n-k)) *
        ((P^(2*k)).coeff 1 * (Q^(2*(n-k))).coeff 1) by ring, hm]
  rfl

theorem beta_one_moment {A B : Type} [Group A] [Group B] (P : GA A) (Q : GA B)
    (hp : adj P = P) (hq : adj Q = Q) (n : ℕ) :
    ((adj (alpha P Q) * alpha P Q)^n).coeff (1,1,Multiplicative.ofAdd 1) =
      ∑ k ∈ Finset.range (n+1), ((2*(k : ℂ)-(n : ℂ))/((n : ℂ)+1)) * binomialMass n k *
        ((P^(2*k)).coeff 1 * (Q^(2*(n-k))).coeff 1) := by
  rw [beta_power_coeff P Q hp hq]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa using hk
  have h : k+(n-k)=n := Nat.add_sub_of_le hkn
  have hm := cyclicMass_choose k (n-k)
  rw [h] at hm
  change (n.choose k : ℂ) * (_ * _ * cyclicHarmonic k (n-k)) = _
  rw [cyclicHarmonic_factor, Nat.cast_sub hkn]
  have h1 : (k:ℂ)-((n:ℂ)-(k:ℂ)) = 2*(k:ℂ)-(n:ℂ) := by ring
  have h2 : (k:ℂ)+((n:ℂ)-(k:ℂ))+1 = (n:ℂ)+1 := by ring
  rw [h1,h2]
  calc
    _ = ((2*(k : ℂ)-(n : ℂ))/((n : ℂ)+1)) * ((n.choose k : ℂ) * cyclicMass k (n-k)) *
        ((P^(2*k)).coeff 1 * (Q^(2*(n-k))).coeff 1) := by ring
    _ = _ := by rw [hm]; rfl

end

end MO303786

end

/- MixedExpectation.lean -/
section

open Filter Topology
open scoped BigOperators

namespace MO303786

/-- The affine score of the first Laurent coefficient on a row of mixed moments. -/
noncomputable def score (n k : ℕ) : ℝ :=
  (2 * (k : ℝ) - n) / (n+1 : ℝ)

noncomputable def expectedScore (m : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), m n k * score n k

noncomputable def massOn (m : ℕ → ℕ → ℝ) (n : ℕ) (P : ℕ → Prop)
    [DecidablePred P] : ℝ :=
  ∑ k ∈ (Finset.range (n+1)).filter P, m n k

private theorem score_bounds {n k : ℕ} (hk : k ≤ n) :
    -1 ≤ score n k ∧ score n k ≤ 1 := by
  have hn : (0 : ℝ) < n+1 := by positivity
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  unfold score
  exact ⟨(le_div_iff₀ hn).mpr (by linarith), (div_le_iff₀ hn).mpr (by linarith)⟩

private theorem one_sub_score (n k : ℕ) :
    1 - score n k = (2*((n : ℝ)-k)+1)/(n+1) := by
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  unfold score
  field_simp
  ring

private theorem one_add_score (n k : ℕ) :
    1 + score n k = (2*(k : ℝ)+1)/(n+1) := by
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  unfold score
  field_simp
  ring

private theorem expectation_gap_bound
    (m : ℕ → ℕ → ℝ) (n : ℕ) (hm : ∀ k ≤ n, 0 ≤ m n k)
    (hMass : ∑ k ∈ Finset.range (n+1), m n k = 1)
    (sgn : ℝ) (side : ℕ → ℝ) (hside : ∀ k ≤ n, 0 ≤ side k ∧ side k ≤ n)
    (hg : ∀ k, 1 - sgn * score n k = (2*side k+1)/(n+1 : ℝ))
    {d : ℝ} (hd : 0 ≤ d) :
    letI : DecidablePred (fun k => d * n ≤ side k) := Classical.decPred _
    0 ≤ 1 - sgn * expectedScore m n ∧
    1 - sgn * expectedScore m n ≤
      2 * massOn m n (fun k => d * n ≤ side k) + (2*d+1/(n+1 : ℝ)) := by
  classical
  have hsum : 1 - sgn * expectedScore m n =
      ∑ k ∈ Finset.range (n+1), m n k * (1 - sgn * score n k) := by
    unfold expectedScore
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hMass, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsum]
  refine ⟨Finset.sum_nonneg (fun k hk => ?_), ?_⟩
  · have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hg]
    exact mul_nonneg (hm k hkn)
      (div_nonneg (by linarith [(hside k hkn).1]) (by positivity))
  unfold massOn
  rw [Finset.sum_filter, Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1),
        (2 * (if d * n ≤ side k then m n k else 0) + m n k * (2*d+1/(n+1 : ℝ))) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hn : (0 : ℝ) < n+1 := by positivity
      have hm0 := hm k hkn
      rw [hg]
      by_cases hkbad : d * (n : ℝ) ≤ side k
      · rw [if_pos hkbad]
        have hb : (2*side k+1)/(n+1 : ℝ) ≤ 2 :=
          (div_le_iff₀ hn).mpr (by linarith [(hside k hkn).2])
        apply (mul_le_mul_of_nonneg_left hb hm0).trans
        rw [mul_comm (m n k) 2]
        exact le_add_of_nonneg_right (mul_nonneg hm0 (by positivity))
      · rw [if_neg hkbad, mul_zero, zero_add]
        apply mul_le_mul_of_nonneg_left _ hm0
        have hs : side k ≤ d*((n : ℝ)+1) := by
          linarith [(not_le.mp hkbad), hd]
        apply (div_le_iff₀ hn).mpr
        have hz : (1/((n : ℝ)+1))*(n+1) = 1 := div_mul_cancel₀ _ hn.ne'
        rw [add_mul, hz]
        linarith
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hMass, one_mul]

theorem expectedScore_one_gap
    (m : ℕ → ℕ → ℝ) (n : ℕ) (hm : ∀ k ≤ n, 0 ≤ m n k)
    (hMass : ∑ k ∈ Finset.range (n+1), m n k = 1)
    {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ 1 - expectedScore m n ∧
    1 - expectedScore m n ≤
      2 * massOn m n (fun k => d * n ≤ (n : ℝ) - k) + (2*d+1/(n+1 : ℝ)) := by
  classical
  have hh : ∀ k ≤ n, 0 ≤ (n : ℝ)-k ∧ (n : ℝ)-k ≤ n := by
    intro k hk
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
    exact ⟨sub_nonneg.mpr hkn, sub_le_self _ (by positivity)⟩
  simpa only [one_mul] using expectation_gap_bound m n hm hMass 1 (fun k => (n : ℝ)-k)
    hh (fun k => by rw [one_mul,one_sub_score]) hd

theorem expectedScore_neg_one_gap
    (m : ℕ → ℕ → ℝ) (n : ℕ) (hm : ∀ k ≤ n, 0 ≤ m n k)
    (hMass : ∑ k ∈ Finset.range (n+1), m n k = 1)
    {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ 1 + expectedScore m n ∧
    1 + expectedScore m n ≤
      2 * massOn m n (fun k => d * n ≤ (k : ℝ)) + (2*d+1/(n+1 : ℝ)) := by
  classical
  have hh : ∀ k ≤ n, 0 ≤ (k : ℝ) ∧ (k : ℝ) ≤ n := by
    intro k hk
    exact ⟨by positivity, by exact_mod_cast hk⟩
  simpa only [neg_mul, one_mul, sub_neg_eq_add] using
    expectation_gap_bound m n hm hMass (-1) (fun k => (k : ℝ)) hh
      (fun k => by rw [neg_mul,one_mul,sub_neg_eq_add,one_add_score]) hd

end MO303786

end

/- MixedRows.lean -/
section

namespace MO303786

open Filter Topology
open scoped BigOperators
open MonoidAlgebra
open OMA.S_mo_303786 (adj)
noncomputable section

def rowWeight (n k : ℕ) : ℝ :=
  (4:ℝ)⁻¹^n * ((2*k).choose k : ℝ) * ((2*(n-k)).choose (n-k) : ℝ)

theorem binomialMass_real (n k : ℕ) : (rowWeight n k : ℂ) = binomialMass n k := by
  simp [rowWeight, binomialMass]

theorem rowWeight_nonneg (n k : ℕ) : 0 ≤ rowWeight n k := by
  unfold rowWeight
  positivity

theorem rowWeight_sum (n : ℕ) : ∑ k ∈ Finset.range (n+1), rowWeight n k = 1 := by
  have hh := beta_zero_moment (1 : GA Cyclic) (1 : GA Cyclic) adj_one adj_one n
  have h := beta_identity (1 : GA Cyclic) (1 : GA Cyclic) adj_one adj_one
  simp only [one_pow, map_one, one_mul] at h
  rw [← map_add, cosine_add_sine, map_one] at h
  rw [h] at hh
  simp only [one_pow] at hh
  simp only [MonoidAlgebra.one_def, coeff_single, Finsupp.single_eq_same, mul_one] at hh
  have hcast : ((∑ k ∈ Finset.range (n+1), rowWeight n k : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]
    simp only [binomialMass_real]
    change (Finsupp.single (1 : productGroup Cyclic Cyclic) (1 : ℂ)) 1 = _ at hh
    rw [Finsupp.single_eq_same] at hh
    exact hh.symm
  exact_mod_cast hcast

private theorem central_mass_lower (n : ℕ) :
    1/(2*(n:ℝ)+1) ≤ (4:ℝ)⁻¹^n * ((2*n).choose n : ℝ) := by
  have h : (4:ℝ)^n ≤ (2*(n:ℝ)+1)*((2*n).choose n : ℝ) := by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_central_binom n
  rw [inv_pow, inv_mul_eq_div]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa [mul_comm] using h)

theorem rowWeight_end_lower (n : ℕ) :
    1/(2*(n:ℝ)+1) ≤ rowWeight n 0 ∧ 1/(2*(n:ℝ)+1) ≤ rowWeight n n := by
  constructor <;> simpa [rowWeight] using central_mass_lower n

def mixedTotal (p q : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), rowWeight n k * p k * q (n-k)

def mixedRow (p q : ℕ → ℝ) (n k : ℕ) : ℝ :=
  rowWeight n k * p k * q (n-k) / mixedTotal p q n

private theorem mixed_nonneg (p q : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n) (n k : ℕ) :
    0 ≤ rowWeight n k * p k * q (n-k) := mul_nonneg (mul_nonneg (rowWeight_nonneg _ _) (hp _)) (hq _)

theorem mixedTotal_end_lower (p q : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n)
    (hp0 : p 0 = 1) (hq0 : q 0 = 1) (n : ℕ) :
    p n/(2*(n:ℝ)+1) ≤ mixedTotal p q n ∧ q n/(2*(n:ℝ)+1) ≤ mixedTotal p q n := by
  have hl (k : ℕ) (hk : k ∈ Finset.range (n+1)) := Finset.single_le_sum
    (fun j _ => mixed_nonneg p q hp hq n j) hk
  constructor
  · have h := hl n (Finset.self_mem_range_succ n)
    simp only [Nat.sub_self, hq0, mul_one] at h
    apply le_trans _ h
    rw [div_eq_mul_one_div, mul_comm (p n)]
    exact mul_le_mul_of_nonneg_right (rowWeight_end_lower n).2 (hp n)
  · have h := hl 0 (Finset.mem_range.mpr (by omega))
    simp only [Nat.sub_zero, hp0, mul_one] at h
    apply le_trans _ h
    rw [div_eq_mul_one_div, mul_comm (q n)]
    exact mul_le_mul_of_nonneg_right (rowWeight_end_lower n).1 (hq n)

theorem mixedTotal_pos (p q : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hp0 : p 0 = 1) (hq0 : q 0 = 1) (n : ℕ) : 0 < mixedTotal p q n :=
  (div_pos (hp n) (by positivity)).trans_le
    (mixedTotal_end_lower p q (fun i => (hp i).le) (fun i => (hq i).le) hp0 hq0 n).1

theorem mixedTotal_le_one (p q : ℕ → ℝ) (_hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n)
    (hp' : ∀ n, p n ≤ 1) (hq' : ∀ n, q n ≤ 1) (n : ℕ) : mixedTotal p q n ≤ 1 := by
  rw [← rowWeight_sum n]
  apply Finset.sum_le_sum
  intro k _
  rw [mul_assoc]
  have h := mul_le_mul (hp' k) (hq' (n-k)) (hq _) zero_le_one
  rw [one_mul] at h
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (rowWeight_nonneg _ _)

theorem mixedRow_nonneg (p q : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n)
    {n : ℕ} (hn : 0 ≤ mixedTotal p q n) (k : ℕ) : 0 ≤ mixedRow p q n k :=
  div_nonneg (mixed_nonneg p q hp hq n k) hn

theorem mixedRow_sum (p q : ℕ → ℝ) {n : ℕ} (hn : mixedTotal p q n ≠ 0) :
    ∑ k ∈ Finset.range (n+1), mixedRow p q n k = 1 := by
  simp only [mixedRow, ← Finset.sum_div]
  exact div_self hn

private theorem mixed_tail_bound (p q : ℕ → ℝ)
    {n : ℕ} (hn : 0 < mixedTotal p q n) (C : ℝ) (hC : 0 ≤ C)
    (bad : ℕ → Prop) [DecidablePred bad] (hbad : ∀ k ≤ n, bad k → p k*q (n-k) ≤ C) :
    massOn (mixedRow p q) n bad ≤ C / mixedTotal p q n := by
  unfold massOn
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), (rowWeight n k * C / mixedTotal p q n) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn : k≤n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hb : bad k
      · rw [if_pos hb, mixedRow, mul_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hbad k hkn hb)
          (rowWeight_nonneg _ _)) hn.le
      · rw [if_neg hb]
        exact div_nonneg (mul_nonneg (rowWeight_nonneg _ _) hC) hn.le
    _ = _ := by rw [← Finset.sum_div, ← Finset.sum_mul, rowWeight_sum, one_mul]

theorem mixedRow_left_tail (p q : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hp0 : p 0 = 1) (hq0 : q 0 = 1) (hp' : ∀ n, p n ≤ 1)
    (hq' : Antitone q) (n : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    massOn (mixedRow p q) n (fun k => d*(n:ℝ) ≤ (n:ℝ)-k) ≤
      (2*(n:ℝ)+1)*q ⌊d*(n:ℝ)⌋₊ / p n := by
  classical
  have hn := mixedTotal_pos p q hp hq hp0 hq0 n
  apply (mixed_tail_bound p q hn _ (hq _).le _ ?_).trans
  · have hl := (mixedTotal_end_lower p q (fun i => (hp i).le) (fun i => (hq i).le) hp0 hq0 n).1
    have hc : 0 < (2*(n:ℝ)+1) := by positivity
    have he : q ⌊d*(n:ℝ)⌋₊ / (p n/(2*(n:ℝ)+1)) =
        (2*(n:ℝ)+1)*q ⌊d*(n:ℝ)⌋₊ / p n := by field_simp
    rw [← he]
    exact div_le_div_of_nonneg_left (hq _).le (div_pos (hp n) hc) hl
  · intro k hk hbad
    have h0 : 0 ≤ d*(n:ℝ) := mul_nonneg hd (by positivity)
    have hfloor : ⌊d*(n:ℝ)⌋₊ ≤ n-k := by
      have hh : (⌊d*(n:ℝ)⌋₊ : ℝ) ≤ ((n-k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk]
        exact (Nat.floor_le h0).trans hbad
      exact_mod_cast hh
    calc
      _ ≤ 1*q (n-k) := mul_le_mul_of_nonneg_right (hp' _) (hq _).le
      _ ≤ _ := by rw [one_mul]; exact hq' hfloor

theorem mixedRow_right_tail (p q : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hp0 : p 0 = 1) (hq0 : q 0 = 1) (hp' : Antitone p)
    (hq' : ∀ n, q n ≤ 1) (n : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    massOn (mixedRow p q) n (fun k => d*(n:ℝ) ≤ (k:ℝ)) ≤
      (2*(n:ℝ)+1)*p ⌊d*(n:ℝ)⌋₊ / q n := by
  classical
  have hn := mixedTotal_pos p q hp hq hp0 hq0 n
  apply (mixed_tail_bound p q hn _ (hp _).le _ ?_).trans
  · have hl := (mixedTotal_end_lower p q (fun i => (hp i).le) (fun i => (hq i).le) hp0 hq0 n).2
    have hc : 0 < (2*(n:ℝ)+1) := by positivity
    have he : p ⌊d*(n:ℝ)⌋₊ / (q n/(2*(n:ℝ)+1)) =
        (2*(n:ℝ)+1)*p ⌊d*(n:ℝ)⌋₊ / q n := by field_simp
    rw [← he]
    exact div_le_div_of_nonneg_left (hp _).le (div_pos (hq n) hc) hl
  · intro k hk hbad
    have h0 : 0 ≤ d*(n:ℝ) := mul_nonneg hd (by positivity)
    have hfloor : ⌊d*(n:ℝ)⌋₊ ≤ k := Nat.cast_le.mp ((Nat.floor_le h0).trans hbad)
    calc
      _ ≤ p k*1 := mul_le_mul_of_nonneg_left (hq' _) (hp _).le
      _ ≤ _ := by rw [mul_one]; exact hp' hfloor

end

end MO303786

end

/- Normalization.lean -/
section

namespace MO303786

open scoped BigOperators
open MonoidAlgebra
open OMA.S_mo_303786 (adj)
noncomputable section

def energy {G : Type} [Group G] (α : GA G) : ℝ :=
  ∑ h ∈ α.coeff.support, ‖α.coeff h‖^2

theorem energy_pos {G : Type} [Group G] (α : GA G) (hn : α.coeff.support.Nonempty) :
    0 < energy α := by
  obtain ⟨h, hh⟩ := hn
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨h, hh, sq_pos_of_pos
    (norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hh))⟩

theorem adj_mul_coeff_right {G : Type} [Group G] (α : GA G) (g : G) :
    (adj α*α).coeff g =
      ∑ h ∈ α.coeff.support, star (α.coeff (h*g⁻¹)) * α.coeff h := by
  rw [coeff_mul_apply_right]
  simp [Finsupp.sum, adj_coeff, mul_inv_rev]

theorem adj_mul_one {G : Type} [Group G] (α : GA G) :
    (adj α*α).coeff 1 = (energy α : ℂ) := by
  rw [adj_mul_coeff_right]
  simp only [inv_one, mul_one, energy, Complex.ofReal_sum, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro h _
  exact Complex.conj_mul' (α.coeff h)

private theorem support_escapes {G : Type} [Group G] (α : GA G)
    (hn : α.coeff.support.Nonempty) {g : G} (hg : orderOf g = 0) :
    ∃ h ∈ α.coeff.support, h*g⁻¹ ∉ α.coeff.support := by
  by_contra! hh
  obtain ⟨a, ha⟩ := hn
  let f : ℕ → G := fun k => a*(g⁻¹)^k
  have hf : ∀ k, f k ∈ α.coeff.support := by
    intro k
    induction k with
    | zero => simpa [f] using ha
    | succ k ih =>
      change a*(g⁻¹)^(k+1) ∈ α.coeff.support
      rw [pow_succ, ← mul_assoc]
      exact hh (f k) ih
  have hinv : ¬ IsOfFinOrder (g⁻¹) := by
    simpa [isOfFinOrder_inv_iff] using (orderOf_eq_zero_iff.mp hg)
  have hi : Function.Injective f := by
    intro x y h
    exact (injective_pow_iff_not_isOfFinOrder.mpr hinv) (mul_left_cancel h)
  have hsub : Set.range f ⊆ (α.coeff.support : Set G) := by
    rintro _ ⟨k, rfl⟩
    exact hf k
  exact (Set.infinite_range_of_injective hi).not_finite (α.coeff.support.finite_toSet.subset hsub)

private theorem shifted_energy_le {G : Type} [Group G] (α : GA G) (g : G) :
    ∑ h ∈ α.coeff.support, ‖α.coeff (h*g⁻¹)‖^2 ≤ energy α := by
  classical
  let shift : G ↪ G := ⟨fun h => h*g⁻¹, fun _ _ => mul_right_cancel⟩
  change ∑ h ∈ α.coeff.support, ‖α.coeff (shift h)‖^2 ≤ energy α
  let both := α.coeff.support ∪ α.coeff.support.map shift
  have hs : α.coeff.support ⊆ both := Finset.subset_union_left
  have ht : α.coeff.support.map shift ⊆ both := Finset.subset_union_right
  calc
    _ = ∑ h ∈ α.coeff.support.map shift, ‖α.coeff h‖^2 :=
      (Finset.sum_map α.coeff.support shift (fun h => ‖α.coeff h‖^2)).symm
    _ ≤ ∑ h ∈ both, ‖α.coeff h‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)
    _ = energy α := by
      symm
      exact Finset.sum_subset hs (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])

theorem norm_adj_mul_lt_energy {G : Type} [Group G] (α : GA G)
    (hn : α.coeff.support.Nonempty) {g : G} (hg : orderOf g = 0) :
    ‖(adj α*α).coeff g‖ < energy α := by
  obtain ⟨h, hh, hzero⟩ := support_escapes α hn hg
  rw [adj_mul_coeff_right]
  calc
    _ ≤ ∑ a ∈ α.coeff.support, ‖star (α.coeff (a*g⁻¹)) * α.coeff a‖ := norm_sum_le _ _
    _ < ∑ a ∈ α.coeff.support, (‖α.coeff (a*g⁻¹)‖^2 + ‖α.coeff a‖^2)/2 := by
      apply Finset.sum_lt_sum
      · intro a _
        rw [norm_mul, norm_star]
        nlinarith [sq_nonneg (‖α.coeff (a*g⁻¹)‖ - ‖α.coeff a‖)]
      · use h, hh
        have hz : α.coeff (h*g⁻¹) = 0 := Finsupp.notMem_support_iff.mp hzero
        have hp : 0 < ‖α.coeff h‖ := norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hh)
        simp only [hz, star_zero, zero_mul, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add]
        positivity
    _ ≤ energy α := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      have he := shifted_energy_le α g
      unfold energy at *
      linarith

def normalScalar {G : Type} [Group G] (α : GA G) : ℂ :=
  (((Real.sqrt (energy α))⁻¹ : ℝ) : ℂ)

def normalize {G : Type} [Group G] (α : GA G) : GA G := normalScalar α • α

private theorem normalScalar_ne_zero {G : Type} [Group G] (α : GA G)
    (hn : α.coeff.support.Nonempty) : normalScalar α ≠ 0 := by
  simp [normalScalar, (Real.sqrt_pos.2 (energy_pos α hn)).ne']

theorem normalize_support {G : Type} [Group G] (α : GA G)
    (hn : α.coeff.support.Nonempty) : (normalize α).coeff.support = α.coeff.support :=
  Finsupp.support_smul_eq (normalScalar_ne_zero α hn)

private theorem normalize_beta {G : Type} [Group G] (α : GA G) :
    adj (normalize α)*normalize α = normalScalar α^2 • (adj α*α) := by
  rw [normalize, adj_smul, smul_mul_smul_comm, pow_two]
  congr 1
  simp [normalScalar]

theorem normalize_beta_one {G : Type} [Group G] (α : GA G)
    (hn : α.coeff.support.Nonempty) : (adj (normalize α)*normalize α).coeff 1 = 1 := by
  rw [normalize_beta]
  simp only [coeff_smul, Finsupp.smul_apply, smul_eq_mul, adj_mul_one, normalScalar,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1
  rw [inv_pow, Real.sq_sqrt (energy_pos α hn).le, inv_mul_cancel₀ (energy_pos α hn).ne']

theorem normalize_beta_strict {G : Type} [Group G] (α : GA G)
    (hn : α.coeff.support.Nonempty) {g : G} (hg : orderOf g = 0) :
    ‖(adj (normalize α)*normalize α).coeff g‖ < 1 := by
  have hn' : (normalize α).coeff.support.Nonempty := normalize_support α hn ▸ hn
  have h := norm_adj_mul_lt_energy (normalize α) hn' hg
  have h1 := normalize_beta_one α hn
  rw [adj_mul_one] at h1
  have henergy : energy (normalize α) = 1 := by exact_mod_cast h1
  rwa [henergy] at h

theorem normalize_ratio {G : Type} [Group G] (α : GA G)
    (hn : α.coeff.support.Nonempty) (n : ℕ) (g : G) :
    ‖((adj (normalize α)*normalize α)^n).coeff g‖ /
        ‖((adj (normalize α)*normalize α)^n).coeff 1‖ =
      ‖((adj α*α)^n).coeff g‖ / ‖((adj α*α)^n).coeff 1‖ := by
  rw [normalize_beta, Algebra.smul_def, (Algebra.commute_algebraMap_left _ _).mul_pow,
    ← map_pow, ← Algebra.smul_def]
  simp only [coeff_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]
  exact mul_div_mul_left _ _ (norm_ne_zero_iff.mpr (pow_ne_zero _ (pow_ne_zero _ (normalScalar_ne_zero α hn))))

end

end MO303786

end

/- MomentSmoothness.lean -/
section

namespace MO303786

open Filter Topology
open scoped BigOperators
open MonoidAlgebra
open OMA.S_mo_303786 (adj)
noncomputable section

theorem energy_nonneg {G : Type} [Group G] (x : GA G) : 0 ≤ energy x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private theorem energy_shift_bound {G : Type} [Group G]
    (x : GA G) (S : Finset G) (g : G) :
    ∑ h ∈ S, ‖x.coeff (h*g⁻¹)‖^2 ≤ energy x := by
  classical
  let shift : G ↪ G := ⟨fun h => h*g⁻¹, fun _ _ => mul_right_cancel⟩
  let both := x.coeff.support ∪ S.map shift
  have hs : x.coeff.support ⊆ both := Finset.subset_union_left
  have ht : S.map shift ⊆ both := Finset.subset_union_right
  calc
    _ = ∑ h ∈ S.map shift, ‖x.coeff h‖^2 :=
      (Finset.sum_map S shift (fun h => ‖x.coeff h‖^2)).symm
    _ ≤ ∑ h ∈ both, ‖x.coeff h‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)
    _ = energy x :=
      (Finset.sum_subset hs (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])).symm

theorem norm_adj_mul_le_energy {G : Type} [Group G] (x y : GA G) (g : G) :
    ‖(adj x*y).coeff g‖ ≤ Real.sqrt (energy x) * Real.sqrt (energy y) := by
  rw [coeff_mul_apply_right]
  simp only [Finsupp.sum, adj_coeff, mul_inv_rev, inv_inv]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, norm_star]
  have h := Finset.sum_mul_sq_le_sq_mul_sq y.coeff.support
    (fun i => ‖x.coeff (i*g⁻¹)‖) (fun i => ‖y.coeff i‖)
  have hy : 0 ≤ energy y := energy_nonneg y
  have hx : 0 ≤ energy x := energy_nonneg x
  have h' := h.trans (mul_le_mul_of_nonneg_right (energy_shift_bound x y.coeff.support g) hy)
  apply (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
  exact h'

private theorem adj_adj {G : Type} [Group G] (x : GA G) : adj (adj x) = x := by
  ext g
  simp only [adj_coeff, inv_inv, star_star]

private theorem energy_sub {G : Type} [Group G] (x y : GA G) :
    energy (x-y) = energy x + energy y - 2*((adj x*y).coeff 1).re := by
  have hre : ((adj y*x).coeff 1).re = ((adj x*y).coeff 1).re := by
    rw [← show adj (adj x*y) = adj y*x by rw [adj_mul, adj_adj], adj_coeff, inv_one]
    rfl
  have hadd : adj (x-y)*(x-y) = adj x*x + adj y*y - (adj x*y + adj y*x) := by
    rw [adj_sub]
    noncomm_ring
  have hh := congrArg (fun f : GA G => (f.coeff 1).re) hadd
  simp only [coeff_add, coeff_sub, Finsupp.add_apply, Finsupp.sub_apply,
    Complex.add_re, Complex.sub_re, adj_mul_one, Complex.ofReal_re, hre] at hh
  linarith

private theorem adj_pow {G : Type} [Group G] (β : GA G) (hβ : adj β = β) (n : ℕ) :
    adj (β^n) = β^n := by
  induction n with
  | zero => simp only [pow_zero, adj_one]
  | succ n ih =>
    calc
      adj (β^(n+1)) = adj β * adj (β^n) := by rw [pow_succ, adj_mul]
      _ = β * β^n := by rw [hβ, ih]
      _ = _ := (pow_succ' β n).symm

private theorem square_pair {G : Type} [Group G] (α τ : GA G) (a k l : ℕ)
    (hτ : adj τ * τ = (adj α*α)^a) :
    adj (τ*(adj α*α)^k) * (τ*(adj α*α)^l) = (adj α*α)^(k+a+l) := by
  let β := adj α*α
  have hβ : adj β = β := by dsimp [β]; rw [adj_mul, adj_adj]
  change adj (τ*β^k) * (τ*β^l) = β^(k+a+l)
  rw [adj_mul, adj_pow _ hβ, pow_add, pow_add]
  change adj τ * τ = β^a at hτ
  rw [← hτ]
  simp only [mul_assoc]

private theorem moment_logConvex {G : Type} [Group G] (α : GA G) (s : ℕ → ℝ)
    (hs : ∀ n, ((adj α*α)^n).coeff 1 = (s n : ℂ)) (n : ℕ) :
    s (n+1)^2 ≤ s n*s (n+2) := by
  obtain ⟨k, hk⟩ : ∃ k, n=2*k ∨ n=2*k+1 := ⟨n/2, by omega⟩
  let β := adj α*α
  obtain ⟨τ, a, hτ, hka⟩ : ∃ (τ : GA G) (a : ℕ), adj τ*τ = β^a ∧ n = k+a+k := by
    rcases hk with hk | hk
    · exact ⟨1, 0, by simp, by omega⟩
    · exact ⟨α, 1, by simp [β], by omega⟩
  let x := τ*β^k
  let y := τ*β^(k+1)
  have hx : (energy x : ℂ) = (s n : ℂ) := by
    rw [← adj_mul_one]
    change (adj (τ*β^k) * (τ*β^k)).coeff 1 = _
    rw [square_pair α τ a k k hτ, ← hka, hs]
  have hy : (energy y : ℂ) = (s (n+2) : ℂ) := by
    rw [← adj_mul_one]
    change (adj (τ*β^(k+1)) * (τ*β^(k+1))).coeff 1 = _
    rw [square_pair α τ a (k+1) (k+1) hτ, show k+1+a+(k+1)=n+2 by omega, hs]
  have hxy : (adj x*y).coeff 1 = (s (n+1) : ℂ) := by
    change (adj (τ*β^k) * (τ*β^(k+1))).coeff 1 = _
    rw [square_pair α τ a k (k+1) hτ, show k+a+(k+1)=n+1 by omega, hs]
  have hx' : energy x = s n := by exact_mod_cast hx
  have hy' : energy y = s (n+2) := by exact_mod_cast hy
  have hh := norm_adj_mul_le_energy x y 1
  rw [hxy, Complex.norm_real, hx', hy'] at hh
  have hx_nonneg : 0 ≤ s n := hx' ▸ energy_nonneg x
  have hy_nonneg : 0 ≤ s (n+2) := hy' ▸ energy_nonneg y
  have h := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hh
  rwa [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hx_nonneg, Real.sq_sqrt hy_nonneg] at h

private theorem successive_ratios_mono {G : Type} [Group G] (α : GA G) (s : ℕ → ℝ)
    (hs : ∀ n, ((adj α*α)^n).coeff 1 = (s n : ℂ)) (hpos : ∀ n, 0 < s n) :
    Monotone (fun n => s (n+1)/s n) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (div_le_div_iff₀ (hpos n) (hpos (n+1))).mpr (by
    simpa only [sq,mul_comm (s (n+2)) (s n)] using moment_logConvex α s hs n)

private theorem successive_ratio_le_one {G : Type} [Group G] (α : GA G) (s : ℕ → ℝ)
    (hs : ∀ n, ((adj α*α)^n).coeff 1 = (s n : ℂ))
    (hpos : ∀ n, 0 < s n) (hbound : ∀ n, s n ≤ 1) (n : ℕ) :
    s (n+1)/s n ≤ 1 := by
  let q := fun n => s (n+1)/s n
  have hmono : Monotone q := successive_ratios_mono α s hs hpos
  change q n ≤ 1
  by_contra! hn
  have hlower (k : ℕ) : q n ^ k * s n ≤ s (n+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hmono' := hmono (show n ≤ n+k by omega)
      have hq : 0 ≤ q (n+k) := div_nonneg (hpos _).le (hpos _).le
      have hnonneg : 0 ≤ q n ^ k * s n := mul_nonneg
        (pow_nonneg ((show (0:ℝ) ≤ 1 by norm_num).trans hn.le) _) (hpos n).le
      have hmul := mul_le_mul hmono' ih hnonneg hq
      rw [show q (n+k)*s (n+k)=s (n+k+1) by
        exact div_mul_cancel₀ _ (hpos (n+k)).ne'] at hmul
      rw [pow_succ', mul_assoc, show n+(k+1)=n+k+1 by omega]
      exact hmul
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hn).eventually_gt_atTop (1/s n)).exists
  have hh := (div_lt_iff₀ (hpos n)).mp hk
  linarith [hlower k, hbound (n+k)]

theorem moment_antitone {G : Type} [Group G] (α : GA G) (s : ℕ → ℝ)
    (hs : ∀ n, ((adj α*α)^n).coeff 1 = (s n : ℂ))
    (hpos : ∀ n, 0 < s n) (hbound : ∀ n, s n ≤ 1) : Antitone s :=
  antitone_nat_of_succ_le (fun n =>
    (div_le_one₀ (hpos n)).mp (successive_ratio_le_one α s hs hpos hbound n))

private theorem ratios_tendsto {G : Type} [Group G] (α : GA G) (s : ℕ → ℝ)
    (hs : ∀ n, ((adj α*α)^n).coeff 1 = (s n : ℂ))
    (hpos : ∀ n, 0 < s n) (hbound : ∀ n, s n ≤ 1) :
    ∃ L > (0 : ℝ), Tendsto (fun n => s (n+1)/s n) atTop (𝓝 L) := by
  let q := fun n => s (n+1)/s n
  have hmono : Monotone q := successive_ratios_mono α s hs hpos
  have hle : ∀ n, q n ≤ 1 := successive_ratio_le_one α s hs hpos hbound
  have hb : BddAbove (Set.range q) := ⟨1, by rintro _ ⟨i,rfl⟩; exact hle i⟩
  refine ⟨⨆ n, q n, ?_, tendsto_atTop_ciSup hmono hb⟩
  exact (div_pos (hpos 1) (hpos 0)).trans_le (le_ciSup hb 0)

private theorem normalize_pair_bound {G : Type} [Group G] (x y : GA G)
    (hx : energy x = 1) (hy : energy y = 1) (g : G) :
    ‖(adj y*y).coeff g - (adj x*x).coeff g‖ ≤ 2*Real.sqrt (energy (y-x)) := by
  have hh : adj y*y - adj x*x = adj (y-x)*y + adj x*(y-x) := by rw [adj_sub]; noncomm_ring
  have hcoeff := congrArg (fun f : GA G => f.coeff g) hh
  simp only [coeff_sub, coeff_add, Finsupp.sub_apply, Finsupp.add_apply] at hcoeff
  rw [hcoeff]
  calc
    _ ≤ ‖(adj (y-x)*y).coeff g‖ + ‖(adj x*(y-x)).coeff g‖ := norm_add_le _ _
    _ ≤ _ := by
      have h₁ := norm_adj_mul_le_energy (y-x) y g
      have h₂ := norm_adj_mul_le_energy x (y-x) g
      rw [hy, Real.sqrt_one, mul_one] at h₁
      rw [hx, Real.sqrt_one, one_mul] at h₂
      linarith

theorem even_ratio_smooth {G : Type} [Group G] (α : GA G) (s : ℕ → ℝ)
    (hs : ∀ n, ((adj α*α)^n).coeff 1 = (s n : ℂ))
    (hpos : ∀ n, 0 < s n) (hbound : ∀ n, s n ≤ 1) (g : G) :
    let r := fun n : ℕ => (((adj α*α)^(2*n)).coeff g).re / s (2*n)
    Tendsto (fun n => |r (n+1) - r n|) atTop (𝓝 0) := by
  dsimp only
  let β := adj α*α
  let c : ℕ → ℝ := fun n => (Real.sqrt (s (2*n)))⁻¹
  let v : ℕ → GA G := fun n => (c n : ℂ) • β^n
  have hβ : adj β = β := by dsimp [β]; rw [adj_mul, adj_adj]
  have hpair (n k : ℕ) (h : G) :
      (adj (v n)*v k).coeff h = ((c n*c k : ℝ) : ℂ) * (β^(n+k)).coeff h := by
    simp only [v, adj_smul, Complex.star_def, Complex.conj_ofReal, adj_pow β hβ,
      smul_mul_smul_comm, ← pow_add, coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      Complex.ofReal_mul]
  have hc (n : ℕ) : c n*c n = (s (2*n))⁻¹ := by
    unfold c
    rw [← mul_inv, ← pow_two, Real.sq_sqrt (hpos _).le]
  have hn (n : ℕ) : energy (v n) = 1 := by
    have hh : (energy (v n) : ℂ) = 1 := by
      rw [← adj_mul_one,hpair,hc,show n+n=2*n by omega,hs,← Complex.ofReal_mul,
        inv_mul_cancel₀ (hpos _).ne', Complex.ofReal_one]
    exact_mod_cast hh
  have hv (n : ℕ) : ((adj (v n)*v n).coeff g).re = ((β^(2*n)).coeff g).re / s (2*n) := by
    rw [hpair,hc,show n+n=2*n by omega,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,div_eq_mul_inv,mul_comm]
  obtain ⟨L,hL,hlim⟩ := ratios_tendsto α s hs hpos hbound
  have ht (j : ℕ) : Tendsto (fun n : ℕ => 2*n+j) atTop atTop :=
    tendsto_atTop.mpr (fun a => eventually_atTop.mpr ⟨a, fun n hn => by omega⟩)
  have hleft : Tendsto (fun n => s (2*n+1)/s (2*n)) atTop (𝓝 L) := by
    simpa only [Function.comp_def, add_zero] using hlim.comp (ht 0)
  have hright : Tendsto (fun n => s (2*n+2)/s (2*n+1)) atTop (𝓝 L) := hlim.comp (ht 1)
  have heq (n : ℕ) : ((adj (v (n+1))*v n).coeff 1).re =
      Real.sqrt (s (2*n+1)/s (2*n)) / Real.sqrt (s (2*n+2)/s (2*n+1)) := by
    rw [hpair, show n+1+n=2*n+1 by omega, hs, ← Complex.ofReal_mul, Complex.ofReal_re,
      Real.sqrt_div (hpos _).le, Real.sqrt_div (hpos _).le]
    dsimp [c]
    rw [show 2*(n+1)=2*n+2 by omega]
    have h0 : Real.sqrt (s (2*n)) ≠ 0 := Real.sqrt_ne_zero'.mpr (hpos _)
    have h1 : Real.sqrt (s (2*n+1)) ≠ 0 := Real.sqrt_ne_zero'.mpr (hpos _)
    have h2 : Real.sqrt (s (2*n+2)) ≠ 0 := Real.sqrt_ne_zero'.mpr (hpos _)
    field_simp [h0,h1,h2]
    nlinarith [Real.sq_sqrt (hpos (2*n+1)).le]
  have hCorr : Tendsto (fun n => ((adj (v (n+1))*v n).coeff 1).re) atTop (𝓝 1) := by
    have h := hleft.sqrt.div hright.sqrt (Real.sqrt_ne_zero'.mpr hL)
    rw [div_self (Real.sqrt_ne_zero'.mpr hL)] at h
    exact h.congr (fun n => (heq n).symm)
  have hEnergy : Tendsto (fun n => energy (v (n+1)-v n)) atTop (𝓝 0) := by
    have h : Tendsto (fun n => (2:ℝ)-2*((adj (v (n+1))*v n).coeff 1).re)
        atTop (𝓝 ((2:ℝ)-2*1)) := tendsto_const_nhds.sub (tendsto_const_nhds.mul hCorr)
    norm_num at h
    exact h.congr (fun n => by rw [energy_sub,hn,hn]; norm_num)
  have hUpper : Tendsto (fun n => (2:ℝ)*Real.sqrt (energy (v (n+1)-v n))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using tendsto_const_nhds.mul hEnergy.sqrt
  apply squeeze_zero (fun _ => abs_nonneg _) _ hUpper
  intro n
  rw [← hv (n+1), ← hv n, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (normalize_pair_bound _ _ (hn n) (hn (n+1)) g)


end

end MO303786

end

/- OppositeLimits.lean -/
section

open Filter Topology

namespace MO303786

/-- Opposite subsequential limits of a real sequence force its absolute values
to diverge whenever consecutive terms differ by a quantity tending to zero. -/
theorem abs_not_convergent_of_opposite_subsequences
    (r : ℕ → ℝ) {p q : ℕ → ℕ}
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hpos : Tendsto (fun n => r (p n)) atTop (𝓝 1))
    (hneg : Tendsto (fun n => r (q n)) atTop (𝓝 (-1)))
    (hstep : Tendsto (fun n => |r (n+1) - r n|) atTop (𝓝 0)) :
    ¬ ∃ l : ℝ, Tendsto (fun n => |r n|) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have hl' : l = 1 := tendsto_nhds_unique (hl.comp hp)
    (by simpa only [abs_one, Function.comp_def] using hpos.abs)
  subst l
  have hm : ∀ᶠ n : ℕ in atTop, (1/2 : ℝ) < |r n| :=
    hl (Ioi_mem_nhds (by norm_num : (1/2 : ℝ) < 1))
  have hd : ∀ᶠ n : ℕ in atTop, |r (n+1) - r n| < 1 :=
    hstep (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hm.and hd)
  have hpN : ∀ᶠ i in atTop, N ≤ p i := hp (eventually_ge_atTop N)
  have hpositive : ∀ᶠ i in atTop, 0 < r (p i) := hpos (Ioi_mem_nhds (by norm_num))
  obtain ⟨i,hi,hr⟩ := (hpN.and hpositive).exists
  have hstay (n : ℕ) (hn : p i ≤ n) : 0 < r n := by
    induction n, hn using Nat.le_induction with
    | base => exact hr
    | succ n hn ih =>
      by_contra! hn'
      have hlarge := (hN (n+1) (hi.trans (hn.trans (Nat.le_succ n)))).1
      rw [abs_of_nonpos hn'] at hlarge
      have hlarge' := (hN n (hi.trans hn)).1
      rw [abs_of_pos ih] at hlarge'
      have hsmall := (abs_lt.mp (hN n (hi.trans hn)).2).1
      linarith
  have hqN : ∀ᶠ j in atTop, p i ≤ q j := hq (eventually_ge_atTop (p i))
  have hnegative : ∀ᶠ j in atTop, r (q j) < 0 := hneg (Iio_mem_nhds (by norm_num))
  obtain ⟨j,hj,hrj⟩ := (hqN.and hnegative).exists
  exact (not_lt_of_gt (hstay (q j) hj)) hrj

end MO303786

end

/- ConditionalDisproof.lean -/
section

namespace MO303786

open Filter Topology
open scoped BigOperators
open MonoidAlgebra
open OMA.S_mo_303786 (adj)
noncomputable section

private theorem massOn_nonneg (p q : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n)
    {n : ℕ} (hn : 0 ≤ mixedTotal p q n) (P : ℕ → Prop) [DecidablePred P] :
    0 ≤ massOn (mixedRow p q) n P :=
  Finset.sum_nonneg (fun j _ => mixedRow_nonneg p q hp hq hn j)

private theorem gap_limit (f : ℕ → ℝ) (u : ℕ → ℕ)
    (hu : Tendsto u atTop atTop) (hf : ∀ n, 0 ≤ f n)
    (htail : ∀ d ∈ Set.Ioo (0 : ℝ) 1, ∃ bad : ℕ → ℝ, Tendsto bad atTop (𝓝 0) ∧
      ∀ n, f n ≤ 2*bad n + (2*d+1/(((2*u n : ℕ):ℝ)+1))) :
    Tendsto f atTop (𝓝 0) := by
  have hu' : Tendsto (fun n => 2*u n) atTop atTop := tendsto_atTop.mpr (fun m => by
    filter_upwards [hu (eventually_ge_atTop m)] with n hn
    change m ≤ u n at hn
    omega)
  have hterm : Tendsto (fun n => 1/(((2*u n : ℕ):ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hu'
  rw [Metric.tendsto_nhds]
  intro e he
  let d := min (e/8) (1/2 : ℝ)
  have hdm : d ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨bad,hbad,hen⟩ := htail d hdm
  have hb := hbad (Iio_mem_nhds (show (0:ℝ)<e/8 by positivity))
  have ht := hterm (Iio_mem_nhds (show (0:ℝ)<e/4 by positivity))
  have hd : d ≤ e/8 := min_le_left _ _
  filter_upwards [hb,ht] with n hbn htn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf n)]
  change bad n < e/8 at hbn
  change 1/(((2*u n : ℕ):ℝ)+1) < e/4 at htn
  linarith [hen n]

private theorem score_positive_limit (p q : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hp0 : p 0 = 1) (hq0 : q 0 = 1) (hp' : ∀ n, p n ≤ 1) (hq' : Antitone q)
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (htail : ∀ d ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n =>
      (2*((2*u n : ℕ):ℝ)+1)*q ⌊d*((2*u n : ℕ):ℝ)⌋₊ / p (2*u n)) atTop (𝓝 0)) :
    Tendsto (fun n => expectedScore (mixedRow p q) (2*u n)) atTop (𝓝 1) := by
  have hg (n : ℕ) := mixedTotal_pos p q hp hq hp0 hq0 (2*u n)
  have hgap (n : ℕ) {d : ℝ} (hd : 0 ≤ d) :=
    expectedScore_one_gap (mixedRow p q) (2*u n)
      (fun k _ => mixedRow_nonneg p q (fun i => (hp i).le) (fun i => (hq i).le) (hg n).le k)
      (mixedRow_sum p q (hg n).ne') hd
  have hzero := gap_limit (fun n => 1 - expectedScore (mixedRow p q) (2*u n)) u hu
    (fun n => (hgap n (by norm_num : (0:ℝ)≤0)).1) (by
      intro d hd
      refine ⟨_, htail d hd, fun n => ?_⟩
      have ht := mixedRow_left_tail p q hp hq hp0 hq0 hp' hq' (2*u n) hd.1.le
      exact (hgap n hd.1.le).2.trans (by linarith))
  have h : Tendsto (fun n => (1:ℝ) - (1-expectedScore (mixedRow p q) (2*u n))) atTop
      (𝓝 ((1:ℝ)-0)) := tendsto_const_nhds.sub hzero
  simpa only [sub_zero, sub_sub_cancel] using h

private theorem score_negative_limit (p q : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hp0 : p 0 = 1) (hq0 : q 0 = 1) (hp' : Antitone p) (hq' : ∀ n, q n ≤ 1)
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (htail : ∀ d ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n =>
      (2*((2*u n : ℕ):ℝ)+1)*p ⌊d*((2*u n : ℕ):ℝ)⌋₊ / q (2*u n)) atTop (𝓝 0)) :
    Tendsto (fun n => expectedScore (mixedRow p q) (2*u n)) atTop (𝓝 (-1)) := by
  have hg (n : ℕ) := mixedTotal_pos p q hp hq hp0 hq0 (2*u n)
  have hgap (n : ℕ) {d : ℝ} (hd : 0 ≤ d) :=
    expectedScore_neg_one_gap (mixedRow p q) (2*u n)
      (fun k _ => mixedRow_nonneg p q (fun i => (hp i).le) (fun i => (hq i).le) (hg n).le k)
      (mixedRow_sum p q (hg n).ne') hd
  have hzero := gap_limit (fun n => 1 + expectedScore (mixedRow p q) (2*u n)) u hu
    (fun n => (hgap n (by norm_num : (0:ℝ)≤0)).1) (by
      intro d hd
      refine ⟨_, htail d hd, fun n => ?_⟩
      have ht := mixedRow_right_tail p q hp hq hp0 hq0 hp' hq' (2*u n) hd.1.le
      exact (hgap n hd.1.le).2.trans (by linarith))
  have h : Tendsto (fun n => (1+expectedScore (mixedRow p q) (2*u n):ℝ) - 1) atTop
      (𝓝 ((0:ℝ)-1)) := hzero.sub tendsto_const_nhds
  simpa only [zero_sub, add_sub_cancel_left] using h

private theorem mixedTotal_coeff {A B : Type} [Group A] [Group B] (P : GA A) (Q : GA B)
    (hP : adj P=P) (hQ : adj Q=Q) (p q : ℕ → ℝ)
    (hp : ∀ n, (P^(2*n)).coeff 1 = (p n : ℂ)) (hq : ∀ n, (Q^(2*n)).coeff 1 = (q n : ℂ))
    (n : ℕ) : ((adj (alpha P Q)*alpha P Q)^n).coeff 1 = (mixedTotal p q n : ℂ) := by
  change ((adj (alpha P Q)*alpha P Q)^n).coeff (1,1,1) = _
  rw [beta_zero_moment P Q hP hQ]
  simp only [mixedTotal, Complex.ofReal_sum, Complex.ofReal_mul, hp, hq, binomialMass_real]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem mixedScore_coeff {A B : Type} [Group A] [Group B] (P : GA A) (Q : GA B)
    (hP : adj P=P) (hQ : adj Q=Q) (p q : ℕ → ℝ)
    (hp : ∀ n, (P^(2*n)).coeff 1 = (p n : ℂ)) (hq : ∀ n, (Q^(2*n)).coeff 1 = (q n : ℂ))
    (n : ℕ) (hmix : mixedTotal p q n ≠ 0) :
    ((adj (alpha P Q)*alpha P Q)^n).coeff (1,1,Multiplicative.ofAdd 1) =
      ((mixedTotal p q n * expectedScore (mixedRow p q) n : ℝ) : ℂ) := by
  rw [beta_one_moment P Q hP hQ]
  simp only [expectedScore, Finset.mul_sum, Complex.ofReal_sum, hp, hq]
  apply Finset.sum_congr rfl
  intro k hk
  have hcancel : mixedTotal p q n * (mixedRow p q n k * score n k) =
      score n k * (rowWeight n k * p k * q (n-k)) := by
    unfold mixedRow
    field_simp [hmix]
  rw [hcancel]
  simp only [score, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, binomialMass_real, Complex.ofReal_add, Complex.ofReal_one]
  ring

private theorem product_torsion_free {A B : Type} [Group A] [Group B]
    (hA : ∀ g : A, g ≠ 1 → orderOf g = 0) (hB : ∀ g : B, g ≠ 1 → orderOf g = 0) :
    ∀ g : productGroup A B, g ≠ 1 → orderOf g = 0 := by
  rintro ⟨a,b,c⟩ hne
  apply orderOf_eq_zero_iff.mpr
  intro hf
  have h := IsOfFinOrder.prod_iff.mp hf
  have hab := IsOfFinOrder.prod_iff.mp h.2
  have ha : a = 1 := by
    by_contra hn
    exact (orderOf_eq_zero_iff.mp (hA a hn)) h.1
  have hb : b = 1 := by
    by_contra hn
    exact (orderOf_eq_zero_iff.mp (hB b hn)) hab.1
  have hc : c = 1 := (isOfFinOrder_iff_eq_one c).mp hab.2
  exact hne (by rw [ha,hb,hc]; rfl)

theorem disproof_of_crossing_return {A B : Type} [Group A] [Group B]
    (hA : ∀ g : A, g ≠ 1 → orderOf g = 0) (hB : ∀ g : B, g ≠ 1 → orderOf g = 0)
    (P : GA A) (Q : GA B) (hP : adj P=P) (hQ : adj Q=Q)
    {a : A} (ha : a ≠ 1) (hPa : P.coeff a ≠ 0)
    (p q : ℕ → ℝ) (hp : ∀ n, (P^(2*n)).coeff 1 = (p n : ℂ))
    (hq : ∀ n, (Q^(2*n)).coeff 1 = (q n : ℂ))
    (hposp : ∀ n, 0 < p n) (hposq : ∀ n, 0 < q n)
    (hp0 : p 0 = 1) (hq0 : q 0 = 1) (hmp : Antitone p) (hmq : Antitone q)
    (u v : ℕ → ℕ) (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (hleft : ∀ d ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n =>
      (2*((2*u n : ℕ):ℝ)+1)*q ⌊d*((2*u n : ℕ):ℝ)⌋₊ / p (2*u n)) atTop (𝓝 0))
    (hright : ∀ d ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n =>
      (2*((2*v n : ℕ):ℝ)+1)*p ⌊d*((2*v n : ℕ):ℝ)⌋₊ / q (2*v n)) atTop (𝓝 0)) :
    ¬ OMA.S_mo_303786.ConvergenceClaim := by
  intro claim
  let α := alpha P Q
  let s := mixedTotal p q
  let g : productGroup A B := (1,1,Multiplicative.ofAdd 1)
  let r : ℕ → ℝ := fun n => expectedScore (mixedRow p q) (2*n)
  have hg : g ≠ 1 := by
    intro hh
    have h := congrArg (fun x : productGroup A B => x.2.2) hh
    exact (by decide : (Multiplicative.ofAdd (1:ℤ) : Cyclic) ≠ 1) h
  have card := alpha_support_card P Q ha hPa
  have hne : α.coeff.support.Nonempty := Finset.card_pos.mp (by change 0 < (alpha P Q).coeff.support.card; omega)
  have ht := product_torsion_free hA hB
  obtain ⟨L,hL⟩ := claim (productGroup A B) ht (normalize α)
    (by rwa [normalize_support α hne]) (normalize_beta_one α hne)
    (fun x hx => normalize_beta_strict α hne (ht x hx)) g hg
  have hp' (i : ℕ) : p i ≤ 1 := hp0 ▸ hmp (Nat.zero_le i)
  have hq' (i : ℕ) : q i ≤ 1 := hq0 ▸ hmq (Nat.zero_le i)
  have hs (n : ℕ) : ((adj α*α)^n).coeff 1 = (s n : ℂ) :=
    mixedTotal_coeff P Q hP hQ p q hp hq n
  have hpos (n : ℕ) : 0 < s n := mixedTotal_pos p q hposp hposq hp0 hq0 n
  have hbound (n : ℕ) : s n ≤ 1 :=
    mixedTotal_le_one p q (fun i => (hposp i).le) (fun i => (hposq i).le) hp' hq' n
  have hscore (n : ℕ) : ((adj α*α)^n).coeff g =
      ((s n * expectedScore (mixedRow p q) n : ℝ) : ℂ) :=
    mixedScore_coeff P Q hP hQ p q hp hq n (hpos n).ne'
  have heven : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop.mpr (fun a => eventually_atTop.mpr ⟨a, fun n hn => by omega⟩)
  have habs : Tendsto (fun n => |r n|) atTop (𝓝 L) := by
    refine (hL.comp heven).congr (fun n => ?_)
    change ‖((adj (normalize α)*normalize α)^(2*n)).coeff g‖ /
      ‖((adj (normalize α)*normalize α)^(2*n)).coeff 1‖ = |r n|
    rw [normalize_ratio α hne, hs, hscore, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (hpos _)]
    exact mul_div_cancel_left₀ _ (hpos _).ne'
  have hstep : Tendsto (fun n => |r (n+1)-r n|) atTop (𝓝 0) := by
    exact (even_ratio_smooth α s hs hpos hbound g).congr (fun n => by
      simp only [hscore, Complex.ofReal_re, mul_div_cancel_left₀ _ (hpos _).ne', r])
  have hposl : Tendsto (fun n => r (u n)) atTop (𝓝 1) :=
    score_positive_limit p q hposp hposq hp0 hq0 hp' hmq u hu hleft
  have hnegl : Tendsto (fun n => r (v n)) atTop (𝓝 (-1)) :=
    score_negative_limit p q hposp hposq hp0 hq0 hmp hq' v hv hright
  exact abs_not_convergent_of_opposite_subsequences r hu hv hposl hnegl hstep ⟨L,habs⟩

end

end MO303786

end

/- LazyWalkBridge.lean -/
section

namespace MO303786

open Filter Topology
open MonoidAlgebra
open OMA.S_mo_303786 (adj)
noncomputable section

def walkReturn {G : Type} [Group G] (s t : G) (n : ℕ) : ℝ :=
  ((lazyWalk ℝ s t)^(2*n)).coeff 1

def walkComplex {G : Type} [Group G] (s t : G) : GA G :=
  mapRingHom G Complex.ofRealHom (lazyWalk ℝ s t)

theorem walkComplex_coeff {G : Type} [Group G] (s t g : G) (n : ℕ) :
    ((walkComplex s t)^n).coeff g = (((lazyWalk ℝ s t)^n).coeff g : ℂ) := by
  rw [walkComplex, ← map_pow, coeff_mapRingHom]
  rfl

theorem walkComplex_selfAdj {G : Type} [Group G] (s t : G) :
    adj (walkComplex s t) = walkComplex s t := by
  ext g
  rw [adj_coeff]
  have hcoeff (h : G) : (walkComplex s t).coeff h = ((lazyWalk ℝ s t).coeff h : ℂ) := by
    simpa only [pow_one] using walkComplex_coeff s t h 1
  rw [hcoeff, hcoeff, Complex.star_def, Complex.conj_ofReal]
  exact_mod_cast (by simpa only [pow_one] using lazyWalk_pow_symm s t g 1)

private theorem lazyWalk_one_coeff_pos {G : Type} [Group G] (s t : G) (n : ℕ) :
    0 < ((lazyWalk ℝ s t)^n).coeff 1 := by
  induction n with
  | zero => simp [pow_zero,MonoidAlgebra.one_def]
  | succ n ih =>
    rw [pow_succ,right_lazyWalk_coeff]
    have h0 := lazyWalk_pow_nonneg s t (1*s⁻¹) n
    have h1 := lazyWalk_pow_nonneg s t (1*s) n
    have h2 := lazyWalk_pow_nonneg s t (1*t⁻¹) n
    have h3 := lazyWalk_pow_nonneg s t (1*t) n
    linarith

theorem walkReturn_pos {G : Type} [Group G] (s t : G) (n : ℕ) :
    0 < walkReturn s t n := lazyWalk_one_coeff_pos s t (2*n)

theorem walkReturn_le_one {G : Type} [Group G] (s t : G) (n : ℕ) :
    walkReturn s t n ≤ 1 := by
  classical
  let x := (lazyWalk ℝ s t)^(2*n)
  change x.coeff 1 ≤ 1
  by_cases hx : (1:G) ∈ x.coeff.support
  · rw [← lazyWalk_pow_mass s t (2*n)]
    exact Finset.single_le_sum (fun g _ => lazyWalk_pow_nonneg s t g (2*n)) hx
  · rw [Finsupp.notMem_support_iff.mp hx]
    norm_num

@[simp] theorem walkReturn_zero {G : Type} [Group G] (s t : G) :
    walkReturn s t 0 = 1 := by simp [walkReturn,MonoidAlgebra.one_def]

theorem walkReturn_antitone {G : Type} [Group G] (s t : G) :
    Antitone (walkReturn s t) := by
  apply moment_antitone (walkComplex s t)
  · intro n
    rw [walkComplex_selfAdj, ← pow_two, ← pow_mul, walkComplex_coeff]
    rfl
  · exact walkReturn_pos s t
  · exact walkReturn_le_one s t

theorem walkComplex_first_ne_zero {G : Type} [Group G] (s t : G) :
    (walkComplex s t).coeff s ≠ 0 := by
  classical
  have h : (walkComplex s t).coeff s = ((lazyWalk ℝ s t).coeff s : ℂ) := by
    simpa only [pow_one] using walkComplex_coeff s t s 1
  rw [h]
  suffices 0 < (lazyWalk ℝ s t).coeff s by exact_mod_cast this.ne'
  have hNonneg (a : G) (r : ℝ) (hr : 0 ≤ r) :
      0 ≤ (Finsupp.single a r) s := by
    rw [Finsupp.single_apply]
    split_ifs <;> positivity
  simp only [lazyWalk, coeff_add, Finsupp.add_apply, coeff_single, Finsupp.single_eq_same]
  linarith [hNonneg 1 (1/2) (by norm_num), hNonneg s⁻¹ (1/8) (by norm_num),
    hNonneg t (1/8) (by norm_num), hNonneg t⁻¹ (1/8) (by norm_num)]

theorem disproof_of_crossing_lazyWalk {A B : Type} [Group A] [Group B]
    (hA : ∀ g : A, g ≠ 1 → orderOf g = 0) (hB : ∀ g : B, g ≠ 1 → orderOf g = 0)
    (sA tA : A) (sB tB : B) (hsA : sA ≠ 1)
    (u v : ℕ → ℕ) (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (hleft : ∀ d ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n =>
      (2*((2*u n : ℕ):ℝ)+1)*walkReturn sB tB ⌊d*((2*u n : ℕ):ℝ)⌋₊ /
        walkReturn sA tA (2*u n)) atTop (𝓝 0))
    (hright : ∀ d ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n =>
      (2*((2*v n : ℕ):ℝ)+1)*walkReturn sA tA ⌊d*((2*v n : ℕ):ℝ)⌋₊ /
        walkReturn sB tB (2*v n)) atTop (𝓝 0)) :
    ¬ OMA.S_mo_303786.ConvergenceClaim :=
  disproof_of_crossing_return hA hB (walkComplex sA tA) (walkComplex sB tB)
    (walkComplex_selfAdj sA tA) (walkComplex_selfAdj sB tB) hsA (walkComplex_first_ne_zero sA tA)
    (walkReturn sA tA) (walkReturn sB tB) (fun n => walkComplex_coeff sA tA 1 (2*n))
    (fun n => walkComplex_coeff sB tB 1 (2*n)) (walkReturn_pos sA tA) (walkReturn_pos sB tB)
    (walkReturn_zero sA tA) (walkReturn_zero sB tB) (walkReturn_antitone sA tA)
    (walkReturn_antitone sB tB) u v hu hv hleft hright

end

end MO303786

end

/- RateSeparation.lean -/
section

open Filter Topology

namespace MO303786

/-- A polynomial factor does not affect separation between distinct powers in
the exponents of two stretched exponential estimates. -/
theorem tendsto_rate_separation {c C : ℝ} (hc : 0 < c) {p q : ℕ} (hpq : p < q) (m : ℕ) :
    Tendsto (fun x : ℝ => (2 * x^m + 1) * Real.exp (-c * x^q) / Real.exp (-C * x^p))
      atTop (𝓝 0) := by
  let b := c / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hterm (r : ℕ) : Tendsto (fun x : ℝ => x^r * Real.exp (-b * x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r b hb
  have hsum : Tendsto (fun x : ℝ => (2 * x^m + 1) * Real.exp (-b * x)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.exp (-b * x)) atTop (𝓝 0) := by simpa using hterm 0
    simpa only [Pi.add_apply, add_mul, mul_assoc, one_mul, mul_zero, zero_add] using
      ((hterm m).const_mul 2).add h0
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx' : 0 ≤ x := by linarith
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (C / b)] with x hx hxC
    have hx' : 0 ≤ x := by linarith
    have hC : C ≤ b * x := by rwa [div_le_iff₀ hb, mul_comm] at hxC
    have hCx : C * x^p ≤ b * x^q := by
      calc
        C * x^p ≤ (b * x) * x^p := mul_le_mul_of_nonneg_right hC (pow_nonneg hx' _)
        _ = b * x^(p+1) := by rw [pow_succ]; ring
        _ ≤ b * x^q := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) hb.le
    have hqx : x ≤ x^q := by
      simpa only [pow_one] using (pow_le_pow_right₀ hx (show 1 ≤ q by omega))
    rw [mul_div_assoc, ← Real.exp_sub]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    dsimp [b] at hCx ⊢
    nlinarith [mul_le_mul_of_nonneg_left hqx hc.le]

/-- Eventually the natural floor of a growing positive multiple keeps
at least half of that multiple. -/
theorem eventually_half_le_natFloor {α : Type*} {l : Filter α} {u : α → ℝ}
    (hu : Tendsto u l atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in l, δ * u x / 2 ≤ (⌊δ * u x⌋₊ : ℝ) := by
  filter_upwards [hu (eventually_ge_atTop (2 / δ))] with x hx
  change 2 / δ ≤ u x at hx
  have h2 : 2 ≤ δ * u x := by rwa [div_le_iff₀ hδ, mul_comm] at hx
  have hf := Nat.lt_floor_add_one (δ * u x)
  linarith

/-- The corresponding ratio converges to zero when the numerator has either
of two exponential upper bounds with the same power. -/
theorem tendsto_rate_separation_max {c₁ c₂ C : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {p q : ℕ} (hpq : p < q) (m : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    Tendsto (fun x : ℝ => (2 * x^m + 1) *
      max (A * Real.exp (-c₁ * x^q)) (Real.exp (-c₂ * x^q)) / Real.exp (-C * x^p))
      atTop (𝓝 0) := by
  let c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  have hlim := (tendsto_rate_separation (C := C) hc hpq m).const_mul (max A 1)
  rw [mul_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    positivity
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hpref : 0 ≤ 2 * x^m + 1 := by positivity
    have hc₁' : Real.exp (-c₁ * x^q) ≤ Real.exp (-c * x^q) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (pow_nonneg hx _)
    have hc₂' : Real.exp (-c₂ * x^q) ≤ Real.exp (-c * x^q) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (pow_nonneg hx _)
    have hh : max (A * Real.exp (-c₁ * x^q)) (Real.exp (-c₂ * x^q)) ≤
        max A 1 * Real.exp (-c * x^q) := by
      apply max_le
      · exact (mul_le_mul_of_nonneg_left hc₁' hA).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
      · exact hc₂'.trans (by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (le_max_right A 1) (Real.exp_nonneg (-c*x^q)))
    calc
      _ ≤ (2*x^m+1) * (max A 1 * Real.exp (-c*x^q)) / Real.exp (-C*x^p) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hpref) (Real.exp_nonneg _)
      _ = _ := by ring

/-- A pair of return bounds with distinct powers gives a vanishing ratio along
any sequence of scales tending to infinity. -/
theorem tendsto_rate_of_bounds {α : Type*} {l : Filter α} {x num den : α → ℝ}
    (hx : Tendsto x l atTop) {c₁ c₂ C : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {p q : ℕ} (hpq : p < q) (m : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hn : ∀ᶠ i in l, 0 ≤ num i)
    (hu : ∀ᶠ i in l, num i ≤
      max (A * Real.exp (-c₁ * (x i)^q)) (Real.exp (-c₂ * (x i)^q)))
    (hl : ∀ᶠ i in l, Real.exp (-C * (x i)^p) ≤ den i) :
    Tendsto (fun i => (4 * (x i)^m + 1) * num i / den i) l (𝓝 0) := by
  have hlim := ((tendsto_rate_separation_max (C := C) hc₁ hc₂ hpq m hA).comp hx).const_mul 2
  rw [mul_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hx (eventually_ge_atTop (0 : ℝ)), hn, hl] with i hi hni hli
    change 0 ≤ x i at hi
    have hden : 0 < den i := (Real.exp_pos _).trans_le hli
    positivity
  · filter_upwards [hx (eventually_ge_atTop (0 : ℝ)), hn, hu, hl] with i hi hni hui hli
    change 0 ≤ x i at hi
    let a := max (A * Real.exp (-c₁ * (x i)^q)) (Real.exp (-c₂ * (x i)^q))
    let b := Real.exp (-C * (x i)^p)
    have ha : 0 ≤ a := hni.trans hui
    have hb : 0 < b := Real.exp_pos _
    have hpoly : 0 ≤ 4 * (x i)^m + 1 := by positivity
    change (4 * (x i)^m + 1) * num i / den i ≤ 2 * ((2 * (x i)^m + 1) * a / b)
    calc
      _ ≤ (4 * (x i)^m + 1) * num i / b :=
        div_le_div_of_nonneg_left (mul_nonneg hpoly hni) hb hli
      _ ≤ (4 * (x i)^m + 1) * a / b :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hui hpoly) hb.le
      _ ≤ (2 * (2 * (x i)^m + 1)) * a / b := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ha) hb.le
        linarith
      _ = _ := by ring

/-- Convert the volume from `m` independent commuting marks into an exponential bound. -/
theorem inverse_mark_volume_le (m : ℕ) (hm : 0 < m) :
    (4 : ℝ) / ((2^m - 1 : ℕ) : ℝ) ≤ 8 * Real.exp (-Real.log 2 * m) := by
  have hp : (2 : ℝ) ≤ (2 : ℝ)^m := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ m by omega))
  have hcast : ((2^m - 1 : ℕ) : ℝ) = (2 : ℝ)^m - 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) m)), Nat.cast_pow]
    norm_num
  have hexp : Real.exp (-Real.log 2 * (m : ℝ)) = ((2 : ℝ)^m)⁻¹ := by
    rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hcast, hexp]
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith

end MO303786

end

/- CrudeRates.lean -/
section

namespace MO303786

theorem crude_lamp_lower_exponent {b K n : ℝ} (hb : 2 ≤ b)
    {u v : ℕ} (huv : u ≤ v) (hu : u ≤ 140)
    (hK : K ≤ 10*b^v) (hn : n ≤ 2*b^(2*u+v)) :
    Real.exp (-(100000:ℝ) * b^(v+1)) ≤
      Real.exp (-4*(1/(b^u)^2)*n - 12*(4*b^u+K+2)*Real.log (2*b^u)) := by
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hR := pow_le_pow_right₀ hb1 huv
  have hpow : 1 ≤ b^v := one_le_pow₀ hb1
  have hpows : b^v ≤ b^(v+1) := pow_le_pow_right₀ hb1 (by omega)
  have hlogb : Real.log b ≤ b := (Real.log_le_sub_one_of_pos hb0).trans (by linarith)
  have hlog2 : Real.log 2 ≤ b := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by linarith)
  have hlog : Real.log (2*b^u) ≤ 141*b := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hb0.ne'), Real.log_pow]
    have hu' : (u : ℝ) ≤ 140 := by exact_mod_cast hu
    calc
      _ ≤ b + (u : ℝ)*b := add_le_add hlog2 (mul_le_mul_of_nonneg_left hlogb (by positivity))
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hu' hb0.le]
  have hlog0 : 0 ≤ Real.log (2*b^u) := Real.log_nonneg (by
    have hu' : 1 ≤ b^u := one_le_pow₀ hb1
    linarith)
  have hbox : 4*b^u+K+2 ≤ 16*b^v := by linarith
  have hcost : 12*(4*b^u+K+2)*Real.log (2*b^u) ≤ (27072:ℝ)*b^(v+1) := by
    have h1 := mul_le_mul_of_nonneg_right hbox hlog0
    have h2 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 16*b^v by positivity)
    rw [pow_succ]
    nlinarith only [h1,h2]
  have htrace : n/(b^u)^2 ≤ 2*b^v := by
    apply (div_le_iff₀ (by positivity : 0 < (b^u)^2)).mpr
    rw [pow_add, Nat.mul_comm 2 u, pow_mul] at hn
    calc
      n ≤ 2*(b^u)^2*b^v := by simpa only [mul_assoc] using hn
      _ = 2*b^v*(b^u)^2 := by ring
  apply Real.exp_le_exp.mpr
  have heq : -4*(1/(b^u)^2)*n = -4*(n/(b^u)^2) := by ring
  rw [heq]
  linarith

theorem scheduled_exp_upper {b n δ : ℝ} (hb : 0 < b) {u q m : ℕ}
    (hm : m = 2*u+q) (hn : δ*b^m ≤ n) :
    Real.exp (-n/(4000000*(b^u)^2)) ≤ Real.exp (-(δ/4000000)*b^q) := by
  apply Real.exp_le_exp.mpr
  have hd : 0 < 4000000*(b^u)^2 := by positivity
  rw [neg_div, neg_mul, neg_le_neg_iff]
  apply (le_div_iff₀ hd).mpr
  rw [hm, pow_add, Nat.mul_comm 2 u, pow_mul] at hn
  calc
    _ = δ*(b^u)^2*b^q := by ring
    _ ≤ n := by simpa only [mul_assoc] using hn

end MO303786

end

/- ReturnSchedules.lean -/
section

open Filter Topology

namespace MO303786

private def slowIndex (j : ℕ) : ℕ := baseScale j ^ 420
private def fastIndex (j : ℕ) : ℕ := baseScale j ^ 28

private theorem indexedPower_tendsto {m : ℕ} (hm : 0 < m) :
    Tendsto (fun j => baseScale j ^ m) atTop atTop := by
  have h : StrictMono (fun j => baseScale j ^ m) := by
    intro i j hij
    exact Nat.pow_lt_pow_left (baseScale_strictMono hij) (by omega)
  exact h.tendsto_atTop

private theorem baseScale_real_tendsto : Tendsto (fun j => (baseScale j : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp baseScale_tendsto

private theorem return_lower_from_counts (D : Set ℤ) (R b n u v : ℕ)
    (hR : 2 ≤ R) (hb : 2 ≤ b) (hP : R = b^u) (huv : u ≤ v) (hu : u ≤ 140)
    (hK : (boxPairs D R).card ≤ 10*b^v) (hn : n ≤ 2*b^(2*u+v)) :
    Real.exp (-(100000:ℝ)*(b:ℝ)^(v+1)) ≤ lampReturn D n := by
  have hP' : (R:ℝ) = (b:ℝ)^u := by exact_mod_cast hP
  have hcost := crude_lamp_lower_exponent (n := (n:ℝ)) (K := ((boxPairs D R).card:ℝ))
    (show (2:ℝ) ≤ b by exact_mod_cast hb) huv hu
    (by exact_mod_cast hK) (by exact_mod_cast hn)
  have hheat := lamp_heat_lower_exp D R hR n
  rw [hP'] at hheat
  exact hcost.trans hheat

private theorem box_dense_lower (j : ℕ) :
    Real.exp (-(100000:ℝ)*(baseScale j:ℝ)^148) ≤ lampReturn denseGapSet (2*slowIndex j) := by
  let R := (denseScale j)^20
  let b := baseScale j
  have hb : 2 ≤ b := two_le_baseScale j
  have hR' : R = b^140 := by simp only [R,denseScale,b,←pow_mul]
  have hR : 2 ≤ R := by
    rw [hR']
    have hp : b^1 ≤ b^140 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [pow_one] at hp
    exact hb.trans hp
  apply return_lower_from_counts denseGapSet R b (2*slowIndex j) 140 147 hR hb hR'
    (by decide) (by decide)
  · have hK0 := boxPairs_dense_low_card j
    change (boxPairs denseGapSet R).card ≤ (4*R+1)*(2*denseScale j) at hK0
    rw [hR'] at hK0
    have hR0 : 1 ≤ b^140 := Nat.succ_le_of_lt (pow_pos (by omega) _)
    have hcount : 4*b^140+1 ≤ 5*b^140 := by omega
    have heq : (5*b^140)*(2*b^7)=10*b^147 := by
      rw [show (147:ℕ)=140+7 by decide,pow_add]
      ring
    rw [hR']
    exact hK0.trans ((Nat.mul_le_mul_right (2*b^7) hcount).trans_eq heq)
  · change 2*b^420 ≤ 2*b^(2*140+147)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

private theorem box_square_lower (j : ℕ) :
    Real.exp (-(100000:ℝ)*(baseScale j:ℝ)^13) ≤ lampReturn squareGapSet (2*fastIndex j) := by
  let b := baseScale j
  let r := b^4
  let R := r^2
  have hb : 2 ≤ b := two_le_baseScale j
  have hR' : R = b^8 := by simp only [R,r,←pow_mul]
  have hR : 2 ≤ R := by
    rw [hR']
    have hp : b^1 ≤ b^8 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [pow_one] at hp
    exact hb.trans hp
  apply return_lower_from_counts squareGapSet R b (2*fastIndex j) 8 12 hR hb hR'
    (by decide) (by decide)
  · have hK0 := boxPairs_square_card r
    change (boxPairs squareGapSet R).card ≤ (4*R+1)*(2*r) at hK0
    rw [hR'] at hK0
    have hR0 : 1 ≤ b^8 := Nat.succ_le_of_lt (pow_pos (by omega) _)
    have hcount : 4*b^8+1 ≤ 5*b^8 := by omega
    have heq : (5*b^8)*(2*b^4)=10*b^12 := by
      rw [show (12:ℕ)=8+4 by decide,pow_add]
      ring
    rw [hR']
    exact hK0.trans ((Nat.mul_le_mul_right (2*b^4) hcount).trans_eq heq)
  · rfl

private theorem marked_dense_upper (j k : ℕ) :
    lampReturn denseGapSet k ≤
      max (8*Real.exp (-Real.log 2*(baseScale j:ℝ)^14))
        (Real.exp (-(k : ℝ)/(4000000*((baseScale j:ℝ)^7)^2))) := by
  let R := denseScale j
  have hR : 0 < R := lt_of_lt_of_le (by decide) (two_le_denseScale j)
  have hg0 : (denseGaps j).Nonempty := Finset.card_pos.mp (by rw [denseGaps_card]; exact hR)
  have h := lamp_return_upper denseGapSet R hR (denseGaps j) hg0 (denseGaps_property j) k
  simpa only [R,denseGaps_card,denseScale,Nat.cast_mul,Nat.cast_pow,←pow_add] using h

private theorem marked_square_upper (j k : ℕ) :
    lampReturn squareGapSet k ≤
      max (8*Real.exp (-Real.log 2*(baseScale j:ℝ)^180))
        (Real.exp (-(k : ℝ)/(4000000*((baseScale j:ℝ)^120)^2))) := by
  let r := (baseScale j)^60
  have hbase : 0 < baseScale j := by have := two_le_baseScale j; omega
  have hr : 0 < r := pow_pos hbase _
  have hg0 : (squareGaps r).Nonempty := Finset.card_pos.mp (by rw [squareGaps_card]; exact hr)
  have h := lamp_return_upper squareGapSet (r^2) (pow_pos hr _) (squareGaps r)
    hg0 (squareGaps_property r) k
  rw [squareGaps_card] at h
  simpa only [r,Nat.cast_mul,Nat.cast_pow,←pow_mul,←pow_add] using h

private theorem crossing_at_exponents
    (slow fast : Set ℤ) {p q m u : ℕ} (hpq : p < q) (hm : m = 2*u+q)
    {d : ℝ} (hd : 0 < d)
    (hLOW : ∀ j, Real.exp (-(100000:ℝ)*(baseScale j:ℝ)^p) ≤
      lampReturn slow (2*(baseScale j)^m))
    (hHIGH : ∀ j k, lampReturn fast k ≤
      max (8*Real.exp (-Real.log 2*(baseScale j:ℝ)^q))
        (Real.exp (-(k : ℝ)/(4000000*((baseScale j:ℝ)^u)^2)))) :
    Tendsto (fun j => (2*((2*(baseScale j)^m : ℕ):ℝ)+1)*
      lampReturn fast ⌊d*((2*(baseScale j)^m : ℕ):ℝ)⌋₊ /
        lampReturn slow (2*(baseScale j)^m)) atTop (𝓝 0) := by
  let x (j : ℕ) := (baseScale j : ℝ)
  let N (j : ℕ) := 2*(baseScale j)^m
  let k (j : ℕ) := ⌊d*(N j:ℝ)⌋₊
  have hseq : Tendsto (fun j => (N j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ (by decide))
        (indexedPower_tendsto (by omega)))
  have hFloor := eventually_half_le_natFloor hseq hd
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd' : 0 < d/4000000 := by positivity
  have hNum0 : ∀ᶠ j in atTop, 0 ≤ lampReturn fast (k j) :=
    Eventually.of_forall (fun _ => lazyWalk_pow_nonneg _ _ _ _)
  have hNum : ∀ᶠ j in atTop, lampReturn fast (k j) ≤
      max (8*Real.exp (-Real.log 2*(x j)^q)) (Real.exp (-(d/4000000)*(x j)^q)) := by
    filter_upwards [hFloor] with j hj
    have hb : 0 < x j := by dsimp [x]; exact_mod_cast (lt_of_lt_of_le (by decide) (two_le_baseScale j))
    have hx : (N j:ℝ) = 2*(x j)^m := by simp [N,x]
    have hn : d*(x j)^m ≤ (k j:ℝ) := by
      change d*(N j:ℝ)/2 ≤ (k j:ℝ) at hj
      rw [hx] at hj
      linarith
    exact (hHIGH j (k j)).trans (max_le_max le_rfl (scheduled_exp_upper (δ := d) hb hm hn))
  have hlim := tendsto_rate_of_bounds (x := x) (C := 100000)
    baseScale_real_tendsto hlog hd' hpq m (show (0:ℝ)≤8 by norm_num)
    hNum0 hNum (Eventually.of_forall hLOW)
  simpa only [N,k,x,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,
    show (2:ℝ)*2=4 by norm_num, ← mul_assoc (2:ℝ) 2] using hlim

theorem convolution_ratio_disproof : ¬ OMA.S_mo_303786.ConvergenceClaim := by
  have hs : positionStep denseGapSet ≠ 1 := by
    intro h
    have hr := congrArg (fun x : LampGroup denseGapSet => x.right.toAdd) h
    change (1:ℤ)=0 at hr
    exact one_ne_zero hr
  apply disproof_of_crossing_lazyWalk
    (fun _ => lampGroup_orderOf_eq_zero) (fun _ => lampGroup_orderOf_eq_zero)
    (positionStep denseGapSet) (lampStep denseGapSet)
    (positionStep squareGapSet) (lampStep squareGapSet) hs
    slowIndex fastIndex (indexedPower_tendsto (by decide)) (indexedPower_tendsto (by decide))
  · intro d hd
    exact crossing_at_exponents denseGapSet squareGapSet
      (show (148:ℕ)<180 by decide) (show (420:ℕ)=2*120+180 by decide)
      hd.1 box_dense_lower marked_square_upper
  · intro d hd
    exact crossing_at_exponents squareGapSet denseGapSet
      (show (13:ℕ)<14 by decide) (show (28:ℕ)=2*7+14 by decide)
      hd.1 box_square_lower marked_dense_upper

end MO303786

end

theorem OMA.disproof : ¬ OMA.S_mo_303786.ConvergenceClaim :=
  _root_.MO303786.convolution_ratio_disproof

/- The cluster-set strengthening in the paper. -/
open Filter Topology
namespace MO303786
/-- Every neighborhood is visited arbitrarily late. -/
def AccumulatesAt (f : ℕ → ℝ) (x : ℝ) : Prop :=
  ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, |f n - x| < ε

theorem accumulatesAt_of_subsequence (f : ℕ → ℝ) {u : ℕ → ℕ} {x : ℝ}
    (hu : Tendsto u atTop atTop) (hx : Tendsto (fun n => f (u n)) atTop (𝓝 x)) :
    AccumulatesAt f x := by
  intro ε he N
  have h1 : ∀ᶠ j in atTop, N ≤ u j := tendsto_atTop.mp hu N
  have h2 : ∀ᶠ j in atTop, |f (u j)-x| < ε := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hx ε he)
  obtain ⟨j,hj,hj'⟩ := (h1.and h2).exists
  exact ⟨_,hj,hj'⟩

theorem interval_of_small_steps (f : ℕ → ℝ) (lo hi x : ℝ) (hx : x ∈ Set.Icc lo hi)
    (hlo : AccumulatesAt f lo) (hhi : AccumulatesAt f hi)
    (hstep : Tendsto (fun n => |f (n+1) - f n|) atTop (𝓝 0)) :
    AccumulatesAt f x := by
  rcases eq_or_lt_of_le hx.1 with heq | h1
  · simpa only [←heq] using hlo
  rcases eq_or_lt_of_le hx.2 with heq | h2
  · simpa only [heq] using hhi
  intro ε he N
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hstep (Iio_mem_nhds he))
  obtain ⟨a,ha,hfa⟩ := hlo (x-lo) (sub_pos.mpr h1) (max M N)
  have fal : f a < x := by have h := (abs_lt.mp hfa).2; linarith
  obtain ⟨b,hb,hfb⟩ := hhi (hi-x) (sub_pos.mpr h2) a
  have fbh : x < f b := by have h := (abs_lt.mp hfb).1; linarith
  have hhit : ∃ j : ℕ, x ≤ f (a+j) := ⟨b-a, by rw [Nat.add_sub_of_le hb]; exact fbh.le⟩
  let j := Nat.find hhit
  have hit : x ≤ f (a+j) := Nat.find_spec hhit
  have hj : j ≠ 0 := by intro hh; rw [hh, Nat.add_zero] at hit; linarith
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have prior : f (a+k) < x := lt_of_not_ge (Nat.find_min hhit (by change k < j; omega))
  have hstep' := hM (a+k) (by omega)
  change |f (a+k+1) - f (a+k)| < ε at hstep'
  have hdelta := (abs_lt.mp hstep').2
  rw [hk] at hit
  refine ⟨a+k+1, by omega, abs_lt.mpr ⟨?_,?_⟩⟩ <;> simp only [Nat.add_succ] at hit <;> linarith
end MO303786

namespace MO303786
open Filter Topology OMA.S_mo_303786
noncomputable section

/-- Every point of the unit interval is attained as an accumulation value of the
normalized absolute coefficient ratio along even powers of the same element. -/
def HasIntervalWitness : Prop :=
  ∃ (G : Type) (_ : Group G), (∀ g : G, g ≠ 1 → orderOf g = 0) ∧
    ∃ (α : GA G) (g : G), g ≠ 1 ∧ 2 ≤ α.coeff.support.card ∧
      (adj α * α).coeff 1 = 1 ∧ (∀ h : G, h ≠ 1 → ‖(adj α * α).coeff h‖ < 1) ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, AccumulatesAt (fun n : ℕ =>
        ‖((adj α * α) ^ (2*n)).coeff g‖ / ‖((adj α * α) ^ (2*n)).coeff 1‖) x
theorem cluster_of_crossing_return {A B : Type} [Group A] [Group B]
    (hA : ∀ g : A, g ≠ 1 → orderOf g = 0) (hB : ∀ g : B, g ≠ 1 → orderOf g = 0)
    (P : GA A) (Q : GA B) (hP : adj P=P) (hQ : adj Q=Q)
    {a : A} (ha : a ≠ 1) (hPa : P.coeff a ≠ 0)
    (p q : ℕ → ℝ) (hp : ∀ n, (P^(2*n)).coeff 1 = (p n : ℂ))
    (hq : ∀ n, (Q^(2*n)).coeff 1 = (q n : ℂ))
    (hposp : ∀ n, 0 < p n) (hposq : ∀ n, 0 < q n)
    (hp0 : p 0 = 1) (hq0 : q 0 = 1) (hmp : Antitone p) (hmq : Antitone q)
    (u v : ℕ → ℕ) (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (hleft : ∀ d ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n =>
      (2*((2*u n : ℕ):ℝ)+1)*q ⌊d*((2*u n : ℕ):ℝ)⌋₊ / p (2*u n)) atTop (𝓝 0))
    (hright : ∀ d ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n =>
      (2*((2*v n : ℕ):ℝ)+1)*p ⌊d*((2*v n : ℕ):ℝ)⌋₊ / q (2*v n)) atTop (𝓝 0)) :
    HasIntervalWitness := by
  let α := alpha P Q
  let s := mixedTotal p q
  let g : productGroup A B := (1,1,Multiplicative.ofAdd 1)
  let r : ℕ → ℝ := fun n => expectedScore (mixedRow p q) (2*n)
  have hg : g ≠ 1 := by
    intro hh
    have h := congrArg (fun x : productGroup A B => x.2.2) hh
    exact (by decide : (Multiplicative.ofAdd (1:ℤ) : Cyclic) ≠ 1) h
  have card := alpha_support_card P Q ha hPa
  have hne : α.coeff.support.Nonempty := Finset.card_pos.mp (by change 0 < (alpha P Q).coeff.support.card; omega)
  have ht := product_torsion_free hA hB
  have hp' (i : ℕ) : p i ≤ 1 := hp0 ▸ hmp (Nat.zero_le i)
  have hq' (i : ℕ) : q i ≤ 1 := hq0 ▸ hmq (Nat.zero_le i)
  have hs (n : ℕ) : ((adj α*α)^n).coeff 1 = (s n : ℂ) :=
    mixedTotal_coeff P Q hP hQ p q hp hq n
  have hpos (n : ℕ) : 0 < s n := mixedTotal_pos p q hposp hposq hp0 hq0 n
  have hbound (n : ℕ) : s n ≤ 1 :=
    mixedTotal_le_one p q (fun i => (hposp i).le) (fun i => (hposq i).le) hp' hq' n
  have hscore (n : ℕ) : ((adj α*α)^n).coeff g =
      ((s n * expectedScore (mixedRow p q) n : ℝ) : ℂ) :=
    mixedScore_coeff P Q hP hQ p q hp hq n (hpos n).ne'
  have hstep : Tendsto (fun n => |r (n+1)-r n|) atTop (𝓝 0) := by
    exact (even_ratio_smooth α s hs hpos hbound g).congr (fun n => by
      simp only [hscore, Complex.ofReal_re, mul_div_cancel_left₀ _ (hpos _).ne', r])
  have hposl : Tendsto (fun n => r (u n)) atTop (𝓝 1) :=
    score_positive_limit p q hposp hposq hp0 hq0 hp' hmq u hu hleft
  have hnegl : Tendsto (fun n => r (v n)) atTop (𝓝 (-1)) :=
    score_negative_limit p q hposp hposq hp0 hq0 hmp hq' v hv hright

  refine ⟨productGroup A B, inferInstance, ht, normalize α, g, hg,
    (by rwa [normalize_support α hne]), normalize_beta_one α hne,
    (fun x hx => normalize_beta_strict α hne (ht x hx)), ?_⟩
  intro x hx
  have hit := interval_of_small_steps r (-1) 1 x
    (show x ∈ Set.Icc (-1:ℝ) 1 from ⟨by linarith [hx.1],hx.2⟩)
    (accumulatesAt_of_subsequence r hv hnegl)
    (accumulatesAt_of_subsequence r hu hposl) hstep
  intro ε he N
  obtain ⟨k,hk,hkn⟩ := hit ε he N
  refine ⟨k,hk,?_⟩
  change abs (‖((adj (normalize α)*normalize α)^(2*k)).coeff g‖ / ‖((adj (normalize α)*normalize α)^(2*k)).coeff 1‖ - x) < ε
  rw [normalize_ratio α hne, hs, hscore, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (hpos _),
    mul_div_cancel_left₀ _ (hpos _).ne']
  change abs (abs (r k) - x) < ε
  have hdist := abs_abs_sub_abs_le_abs_sub (r k) x
  rw [abs_of_nonneg hx.1] at hdist
  exact hdist.trans_lt hkn

theorem cluster_of_crossing_lazyWalk {A B : Type} [Group A] [Group B]
    (hA : ∀ g : A, g ≠ 1 → orderOf g = 0) (hB : ∀ g : B, g ≠ 1 → orderOf g = 0)
    (sA tA : A) (sB tB : B) (hsA : sA ≠ 1)
    (u v : ℕ → ℕ) (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (hleft : ∀ d ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n =>
      (2*((2*u n : ℕ):ℝ)+1)*walkReturn sB tB ⌊d*((2*u n : ℕ):ℝ)⌋₊ /
        walkReturn sA tA (2*u n)) atTop (𝓝 0))
    (hright : ∀ d ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n =>
      (2*((2*v n : ℕ):ℝ)+1)*walkReturn sA tA ⌊d*((2*v n : ℕ):ℝ)⌋₊ /
        walkReturn sB tB (2*v n)) atTop (𝓝 0)) :
    HasIntervalWitness :=
  cluster_of_crossing_return hA hB (walkComplex sA tA) (walkComplex sB tB)
    (walkComplex_selfAdj sA tA) (walkComplex_selfAdj sB tB) hsA (walkComplex_first_ne_zero sA tA)
    (walkReturn sA tA) (walkReturn sB tB) (fun n => walkComplex_coeff sA tA 1 (2*n))
    (fun n => walkComplex_coeff sB tB 1 (2*n)) (walkReturn_pos sA tA) (walkReturn_pos sB tB)
    (walkReturn_zero sA tA) (walkReturn_zero sB tB) (walkReturn_antitone sA tA)
    (walkReturn_antitone sB tB) u v hu hv hleft hright

theorem convolution_ratio_full_interval : HasIntervalWitness := by
  have hs : positionStep denseGapSet ≠ 1 := by
    intro h
    have hr := congrArg (fun x : LampGroup denseGapSet => x.right.toAdd) h
    change (1:ℤ)=0 at hr
    exact one_ne_zero hr
  apply cluster_of_crossing_lazyWalk
    (fun _ => lampGroup_orderOf_eq_zero) (fun _ => lampGroup_orderOf_eq_zero)
    (positionStep denseGapSet) (lampStep denseGapSet)
    (positionStep squareGapSet) (lampStep squareGapSet) hs
    slowIndex fastIndex (indexedPower_tendsto (by decide)) (indexedPower_tendsto (by decide))
  · intro d hd
    exact crossing_at_exponents denseGapSet squareGapSet
      (show (148:ℕ)<180 by decide) (show (420:ℕ)=2*120+180 by decide)
      hd.1 box_dense_lower marked_square_upper
  · intro d hd
    exact crossing_at_exponents squareGapSet denseGapSet
      (show (13:ℕ)<14 by decide) (show (28:ℕ)=2*7+14 by decide)
      hd.1 box_square_lower marked_dense_upper

end
end MO303786

#print axioms OMA.disproof
#print axioms MO303786.convolution_ratio_full_interval
