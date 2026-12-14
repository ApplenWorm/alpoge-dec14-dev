module
public import P.M69642
public import P.M50779
public import P.M60539
public import P.M87874
import P.M19127

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w748890
open v746865 v747052.Sub Matrix
variable {ι ι' κ κ' μ : Type}

theorem v719688 [DecidableEq ι] : w837720 ℚ (1 : Matrix ι ι ℤ) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one

theorem v450865 : w837720 ℚ (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem v146168 [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : w837720 ℚ (s * t) = w837720 ℚ s * w837720 ℚ t :=
    Matrix.map_mul (f := Int.castRingHom ℚ)

theorem v367423 (s t : Matrix κ ι ℤ) : w837720 ℚ (s - t) = w837720 ℚ s - w837720 ℚ t :=
    Matrix.map_sub _ Int.cast_sub s t

theorem w295454 (q : ℤ) (t : Matrix κ ι ℤ) : w837720 ℚ (q • t) = (q : ℚ) • w837720 ℚ t := by
  ext
  simp [w837720]

theorem w443614 (t : Matrix κ ι ℤ) (t' : Matrix κ ι' ℤ) :
    w837720 ℚ (fromCols t t') = fromCols (w837720 ℚ t) (w837720 ℚ t') := by ext i (j | j) <;> rfl

theorem w582225 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι ℤ) :
    w837720 ℚ (fromRows t t') = fromRows (w837720 ℚ t) (w837720 ℚ t') := by ext (i | i) j <;> rfl

theorem w969091 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    w837720 ℚ (fromBlocks t 0 0 t') = fromBlocks (w837720 ℚ t) 0 0 (w837720 ℚ t') := by
  ext (i | i) (j | j) <;> simp [w837720]

theorem v889877 : Function.Injective (w837720 ℚ : Matrix κ ι ℤ → _) :=
    Matrix.map_injective Int.cast_injective

variable [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem w270838 (t : Matrix κ ι ℚ) : 0 < w997575 t := Finset.prod_pos fun p _ => (t p.1 p.2).den_pos

theorem w841073 (t : Matrix κ ι ℚ) : w837720 ℚ (w394675 t) = (w997575 t : ℚ) • t := by
  ext k i
  obtain ⟨c, hc⟩ : (t k i).den ∣ w997575 t :=
    Finset.dvd_prod_of_mem (fun p : κ × ι => (t p.1 p.2).den) (Finset.mem_univ (k, i))
  have e : (w997575 t : ℚ) * t k i = ((c * (t k i).num : ℤ) : ℚ) := by
    rw [hc, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  simp only [w394675, w837720, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [e, Rat.num_intCast]

theorem w876982 (t : Matrix κ ι ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ), q ≠ 0 ∧ w837720 ℚ u = (q : ℚ) • t :=
    ⟨w997575 t, w394675 t, by exact_mod_cast (w270838 t).ne', by rw [w841073, Int.cast_natCast]⟩

theorem w148852 (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ) (u' : Matrix κ' ι' ℤ),
    q ≠ 0 ∧ w837720 ℚ u = (q : ℚ) • t ∧ w837720 ℚ u' = (q : ℚ) • t' := by
  obtain ⟨q, u, hq, hu⟩ := w876982 t
  obtain ⟨q', u', hq', hu'⟩ := w876982 t'
  refine ⟨q * q', q' • u, q • u', mul_ne_zero hq hq', ?_, ?_⟩ <;>
    simp [w295454, hu, hu', smul_smul, mul_comm]

private theorem w993770 {R : Type} [CommRing R] {M : v747052.{0} R} {x : κ → M.W} :
    x ∈ (⊥ : M.Sub κ).1 ↔ x = 0 :=
  Submodule.mem_bot R

omit [Fintype κ] [Fintype κ'] in
private theorem w049889 {W : Type} [Zero W] {a : κ → W} {b : κ' → W} :
    Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]

private theorem w951120 {R : Type} [CommRing R] {M : v747052.{0} R} {t t' : Matrix κ ι R}
    (h : v089970 M.W t = v089970 M.W t') (X : M.Sub ι) : X.map t = X.map t' :=
  Subtype.ext (by rw [v279948, v279948, h])

section Ring
variable {R : Type} [CommRing R] {M : v747052.{0} R} {X : M.Sub ι} {t t' : Matrix κ ι R}

theorem w081855 (h : X ≤ v663963 (t - t') ⊥) {x} (hx : x ∈ X.1) : v089970 M.W t x = v089970 M.W t' x := by
  exact sub_eq_zero.1 <| (w234840 t t' x).symm.trans <| w993770.1 ((show X.1 ≤ _ from h) hx)

theorem v094646 (h : X ≤ v663963 (t - t') ⊥) : X.map t = X.map t' := v747052.Sub.ext fun y => by
  simp only [v501117]
  exact exists_congr fun x => and_congr_right fun hx => by rw [w081855 h hx]

theorem w349900 (h : X ≤ v663963 (t - t') ⊥) : X ⊓ v663963 t ⊥ = X ⊓ v663963 t' ⊥ := v747052.Sub.ext fun x => by
  simp only [v105341, Submodule.mem_inf, v205885, w993770]
  exact and_congr_right fun hx => by rw [w081855 h hx]

theorem w495410 [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    (X.w530411 X' ⊓ v663963 (fromCols t t') ⊥).map (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) =
      X' ⊓ v663963 t' (X.map t) := v747052.Sub.ext fun y => by
  simp only [v501117, v105341, Submodule.mem_inf, v205885, w509559, w993770, w015096,
    w237600, v834731, zero_add]
  constructor
  · rintro ⟨z, ⟨⟨hl, hr⟩, h0⟩, rfl⟩
    exact ⟨hr, _, X.1.neg_mem hl, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right h0⟩
  · rintro ⟨hy, x, hx, e⟩
    refine ⟨Sum.elim (-x) y, ⟨⟨X.1.neg_mem hx, hy⟩, ?_⟩, rfl⟩
    show v089970 M.W t (-x) + v089970 M.W t' y = 0
    rw [map_neg, e, neg_add_cancel]

theorem w191426 [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    X.w530411 X' ⊓ v663963 (fromCols t t') ⊥ ⊓ v663963 (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) ⊥ =
      (X ⊓ v663963 t ⊥).w530411 ⊥ := v747052.Sub.ext fun z => by
  simp only [v105341, Submodule.mem_inf, v205885, w509559, w993770, w015096, w237600,
    v834731, zero_add]
  constructor
  · rintro ⟨⟨⟨hl, -⟩, h0⟩, hr⟩
    exact ⟨⟨hl, by simpa [hr] using h0⟩, hr⟩
  · rintro ⟨⟨hl, h0⟩, hr⟩
    exact ⟨⟨⟨hl, by simp [hr]⟩, by simp [hr, h0]⟩, hr⟩

theorem w578509 (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ' ι' R) :
    X.w530411 X' ⊓ v663963 (fromBlocks t 0 0 t') ⊥ = (X ⊓ v663963 t ⊥).w530411 (X' ⊓ v663963 t' ⊥) := v747052.Sub.ext fun z => by
  simp only [v105341, Submodule.mem_inf, v205885, w509559, w993770, w458368, w237600,
    add_zero, zero_add, w049889]
  exact and_and_and_comm
end Ring

variable {A : v746865} {S : A.M.Sub ι}

theorem w715016 {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : w837720 ℚ u = q • t)
    (S : A.M.Sub ι) : w373349 u S = S.map t := by
  show S.map (w837720 ℚ u) = _
  rw [h]
  refine le_antisymm (w605169 q t S) ?_
  simpa [smul_smul, inv_mul_cancel₀ hq] using w605169 q⁻¹ (q • t) S

theorem v933488 {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : w837720 ℚ u = q • t)
    (S : A.M.Sub ι) : v569334 u S = S ⊓ v663963 t ⊥ := by
  show S ⊓ v663963 (w837720 ℚ u) ⊥ = _
  rw [h]
  congr 1
  exact v747052.Sub.ext fun x => by simp only [v205885, w993770, w744018, smul_eq_zero, hq, false_or]

theorem w325085 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : w373349 (s * t) S = w373349 s (w373349 t S) := by
  show S.map (w837720 ℚ (s * t)) = (S.map (w837720 ℚ t)).map (w837720 ℚ s)
  rw [v747052.Sub.v708928, v146168]

theorem w228437 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    w373349 t (v569334 (s * t) S) = v569334 s (w373349 t S) := by
  show (S ⊓ v663963 (w837720 ℚ (s * t)) ⊥).map (w837720 ℚ t) = S.map (w837720 ℚ t) ⊓ v663963 (w837720 ℚ s) ⊥
  rw [v146168, ← v915491, w394889]

theorem w650706 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : v569334 t (v569334 (s * t) S) = v569334 t S := by
  have h : v663963 (w837720 ℚ t) (⊥ : A.M.Sub κ) ≤ v663963 (w837720 ℚ (s * t)) ⊥ := by
    rw [v146168, ← v747052.Sub.v915491]
    exact v747052.Sub.v698166 _ bot_le
  show S ⊓ v663963 (w837720 ℚ (s * t)) ⊥ ⊓ v663963 (w837720 ℚ t) ⊥ = S ⊓ v663963 (w837720 ℚ t) ⊥
  rw [inf_assoc, inf_eq_right.2 h]

omit [Fintype κ] in
theorem w536719 (e : ι ≃ κ) (x : ι → A.M.W) : v089970 A.M.W (w223589 ℚ e) x = fun k => x (e.symm k) := by
  classical
  rw [show w223589 ℚ e = w996693 ℚ e.symm from
      funext₂ fun _ _ => if_congr e.eq_symm_apply.symm rfl rfl, w491894]
  rfl

theorem w805911 {e : ι ≃ κ} {x : κ → A.M.W} : x ∈ (v639631 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  show x ∈ (S.map (w223589 ℚ e)).1 ↔ _
  simp only [v501117, w536719]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h => ⟨_, h, by simp⟩⟩

theorem w655294 (x : ι ⊕ κ → A.M.W) : v089970 A.M.W (w837720 ℚ (w179921 ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [w830422, w837720, w179921]

omit [Fintype ι] in
theorem w830084 (x : κ → A.M.W) : v089970 A.M.W (w837720 ℚ (w788089 ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  funext j
  cases j with
  | inl i => simp [w830422, w837720, w788089]
  | inr j =>
    rw [w830422, Finset.sum_eq_single j (fun b _ hb => by
        have : (Sum.inr j : ι ⊕ κ) ≠ .inr b := fun h => hb (Sum.inr_injective h).symm
        simp [w837720, w788089, this]) fun h => absurd (Finset.mem_univ _) h]
    simp [w837720, w788089]

omit [Fintype ι] [Fintype κ] in
theorem w537788 {W : Type} (x : ι ⊕ κ → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x :=
    Sum.elim_comp_inl_inr x

theorem w394381 (X : A.M.Sub (ι ⊕ κ)) : v569334 (w179921 ι κ) X = w550236 ⊥ (flat X) := v747052.Sub.ext fun x => by
  show x ∈ (X ⊓ v663963 (w837720 ℚ (w179921 ι κ)) ⊥).1 ↔
    x ∈ ((⊥ : A.M.Sub ι).w530411 (v663963 (w837720 ℚ (w788089 ι κ)) X)).1
  simp only [v105341, Submodule.mem_inf, v205885, w509559, w993770, w655294, w830084]
  rw [and_comm]
  exact and_congr_right fun h0 => by rw [← h0, w537788]

theorem w039631 (X : A.M.Sub κ) : w373349 (w788089 ι κ) X = w550236 ⊥ X := v747052.Sub.ext fun y => by
  show y ∈ (X.map (w837720 ℚ (w788089 ι κ))).1 ↔ y ∈ ((⊥ : A.M.Sub ι).w530411 X).1
  simp only [v501117, w830084, w509559, w993770]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨rfl, hx⟩, fun ⟨h0, hx⟩ => ⟨_, hx, by rw [← h0, w537788]⟩⟩

theorem w402409 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    (v639631 e S).map (t.submatrix f.symm e.symm) = v639631 f (S.map t) := by
  show (S.map (w223589 ℚ e)).map _ = (S.map t).map (w223589 ℚ f)
  rw [v747052.Sub.v708928, v747052.Sub.v708928]
  refine w951120 (LinearMap.ext fun x => ?_) S
  rw [w963817, w963817, w536719, w536719, w041254]
  funext k
  simp [Function.comp_def]

theorem w248944 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    v639631 e S ⊓ v663963 (t.submatrix f.symm e.symm) ⊥ = v639631 e (S ⊓ v663963 t ⊥) := v747052.Sub.ext fun z => by
  simp only [v105341, Submodule.mem_inf, w805911, v205885, w993770, w041254, Equiv.symm_symm,
    Function.comp_def]
  exact and_congr_right fun _ =>
    ⟨fun h => funext fun k => by simpa using congrFun h (f k), fun h => funext fun k => by simp [h]⟩

theorem w500783 (e : ι ≃ κ) (S : A.M.Sub ι) : w322504.w553964 (v639631 e S) = w322504.w553964 S := by
  have hk : S ⊓ v663963 (w223589 ℚ e) ⊥ = ⊥ := v747052.Sub.ext fun x => by
    simp only [v105341, Submodule.mem_inf, v205885, w993770, w536719]
    exact ⟨fun ⟨_, h⟩ => funext fun i => by simpa using congrFun h (e i),
      fun h => ⟨by simp [h], by rw [h]; rfl⟩⟩
  rw [w322504.w361357 (w223589 ℚ e) S, hk, w322504.w629957, add_zero]

variable (d : v622112 A)

private theorem w474286 {U : A.M.Sub Unit} (h : U ∈ A.v160903)
    (h' : Real.binEntropy (w322504.w553964 U) = 0) : d.deg U = 0 :=
  le_antisymm (d.nonpos U (w819018 h)) (by simpa [h'] using d.step U h)

theorem w477330 (e : ι ≃ κ) (hS : A.v968609 S) {T : A.M.Sub κ} (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) :
    d.deg T = d.deg S := by
  rw [show T = v639631 e S from v747052.Sub.ext fun x => by rw [h, w805911]]
  exact d.reindex e S hS

theorem w769495 [IsEmpty ι] (S : A.M.Sub ι) : d.deg S = 0 := by
  have all : ∀ {κ : Type} [Fintype κ] [IsEmpty κ] (T : A.M.Sub κ) (y : κ → A.M.W), y ∈ T.1 :=
    fun T y => Subsingleton.elim 0 y ▸ T.1.zero_mem
  have hS : S = ⊥ := v747052.Sub.ext fun x => iff_of_true (all _ _) (all _ _)
  have h := w477330 d (Equiv.sumEmpty ι ι) (w999643 w870049 w870049) (T := S) fun x =>
    iff_of_true (all _ _) (all _ _)
  rw [d.w530411 _ _ w870049 w870049, ← hS] at h
  linarith

theorem w195057 (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.v968609 (S j)) →
    d.deg (v361912 S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := by
  refine Fintype.induction_empty_option
    (P := fun J [Fintype J] => ∀ S : J → A.M.Sub ι, (∀ j, A.v968609 (S j)) →
      d.deg (v361912 S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j)) ?_ ?_ ?_ J
  · intro α β _ e ih S hS
    let _ := Fintype.ofEquiv β e.symm
    rw [w477330 d ((Equiv.refl ι).prodCongr e) (w929122 fun a => hS (e a)) fun x => by
        simp only [v089462]
        exact ⟨fun h a => h (e a), fun h b => by simpa using h (e.symm b)⟩,
      ih _ fun a => hS (e a)]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro S _
    simp [w769495]
  · intro α _ ih S hS
    let e : (ι × α) ⊕ ι ≃ ι × Option α :=
      ⟨Sum.elim (fun p => (p.1, some p.2)) fun i => (i, none),
        fun p => p.2.elim (.inr p.1) fun a => .inl (p.1, a),
        by rintro (⟨_, _⟩ | _) <;> rfl, by rintro ⟨_, _ | _⟩ <;> rfl⟩
    rw [w477330 d e (w999643 (w929122 fun a => hS (some a)) (hS none)) fun x => by
        simp only [v089462, w509559, Option.forall]
        exact and_comm,
      d.w530411 _ _ (w929122 fun a => hS (some a)) (hS none), ih _ fun a => hS (some a),
      Fintype.sum_option]
    ring

theorem w296861 {U : ι → A.M.Sub Unit} (h : ∀ j, A.v968609 (U j)) : d.deg (w904492.w264436 U) = ∑ j, d.deg (U j) := by
  rw [w477330 d (Equiv.punitProd ι) (w929122 h) fun x => by rw [w904492.w380618, v089462]; rfl,
    w195057 d ι U h]

theorem w978364 : d.deg (⊥ : A.M.Sub ι) = 0 := by
  rw [← w904492.w738055 (J := ι), w296861 d fun _ => w870049]
  exact Finset.sum_eq_zero fun _ _ =>
    w474286 d (w440099 A) (by rw [w322504.w629957, Real.binEntropy_zero])

theorem w379882 : d.deg (⊤ : A.M.Sub ι) = 0 := by
  rw [← w904492.w800802 (J := ι), w296861 d fun _ => w515103]
  refine Finset.sum_eq_zero fun _ _ => w474286 d (w558743 A) ?_
  rw [w322504.w038050, A.mass, Fintype.card_unit, Nat.cast_one, one_mul, Real.binEntropy_one]

end w748890
end w357961
