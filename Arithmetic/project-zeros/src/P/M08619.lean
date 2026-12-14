module
public import P.M67794
public import P.M18644
public import P.M50049
public import P.M70813
public import P.M00286
public import P.M24116
public import P.M90789

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898.w435966.w766389

open w357961 w357961.w080701 w357961.w560388 w903466

theorem w789858 {R : Type} [CommRing R] {r : ℕ} (a b : R) (v : Fin (r + 1) → R) :
    w047857.w786356 a (fun i => w047857.w786356 b v i) = w047857.w786356 (a + b) v := by
  show (w047857.w846005 r a).mulVec ((w047857.w846005 r b).mulVec v) = (w047857.w846005 r (a + b)).mulVec v
  rw [Matrix.mulVec_mulVec, w047857.w700195]

theorem w502178 {R : Type} [CommRing R] {r : ℕ} (v : Fin (r + 1) → R) : w047857.w786356 0 v = v := by
  rw [w047857.w786356, w047857.w582252, Matrix.one_mulVec]

theorem w637126 {R : Type} [CommRing R] {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hM : ∀ i j, i < j → M i j = 0) (F c : Fin (r + 1) → R) (i : Fin (r + 1)) :
    M.mulVec (F + c) i = M i i * F i + ((∑ j, if j < i then M i j * F j else 0) + ∑ j, M i j * c j) := by
  have key : ∀ j, M i j * F j = (if j < i then M i j * F j else 0) + if i = j then M i j * F j else 0 := by
    intro j
    rcases lt_trichotomy j i with h | rfl | h
    · simp [h, h.ne']
    · simp
    · simp [hM i j h, not_lt.mpr h.le, h.ne]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  ring

def w299598 (r : ℕ) (ν Λ : Type) : (Fin (r + 1) × ν) × Λ ≃ (ν × Λ) × Fin (r + 1) where
  toFun x := ((x.1.2, x.2), x.1.1)
  invFun b := ((b.2, b.1.1), b.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def w276425 (r : ℕ) (ν Λ : Type) : (ν × Fin (r + 1)) × Λ ≃ (ν × Λ) × Fin (r + 1) where
  toFun y := ((y.1.1, y.2), y.1.2)
  invFun b := ((b.1.1, b.2), b.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem w803189 {R : Type} [CommRing R] [Fintype R] {r : ℕ} {σ σ' B : Type} [Fintype σ] [Fintype σ']
    [DecidableEq σ] [DecidableEq σ'] (e : σ ≃ B × Fin (r + 1)) (e' : σ' ≃ B × Fin (r + 1))
    (N : B → Matrix (Fin (r + 1)) (Fin (r + 1)) R) (hN : ∀ b, IsUnit (N b).det) {G : w131897 → σ → R}
    (hG : w369767 G) :
    w369767 fun ω (y : σ') => (N (e' y).1).mulVec (fun i => G ω (e.symm ((e' y).1, i))) (e' y).2 := by
  let f : (σ → R) →+ (σ' → R) :=
    { toFun := fun g y => (N (e' y).1).mulVec (fun i => g (e.symm ((e' y).1, i))) (e' y).2
      map_zero' := by
        funext y
        change (N (e' y).1).mulVec (0 : Fin (r + 1) → R) (e' y).2 = 0
        rw [Matrix.mulVec_zero]
        rfl
      map_add' := fun g g' => by
        funext y
        change (N (e' y).1).mulVec ((fun i => g (e.symm ((e' y).1, i))) + fun i => g' (e.symm ((e' y).1, i)))
          (e' y).2 = _
        rw [Matrix.mulVec_add]
        rfl }
  have hf : Function.Surjective f := fun g => by
    refine ⟨fun x => ((N (e x).1)⁻¹.mulVec fun i => g (e'.symm ((e x).1, i))) (e x).2, ?_⟩
    funext y
    change (N (e' y).1).mulVec (fun i => ((N (e (e.symm ((e' y).1, i))).1)⁻¹.mulVec
      fun k => g (e'.symm ((e (e.symm ((e' y).1, i))).1, k))) (e (e.symm ((e' y).1, i))).2) (e' y).2 = g y
    simp only [Equiv.apply_symm_apply]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hN _), Matrix.one_mulVec]
    simp
  exact hG.comp (w904530 f hf)

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

theorem w896122 (S : w911996 D) {n r : ℕ} {a : w047857.w228079 r} (ha : w047857.w192414 n a) (hf : w047857.w518834 p a)
    (t : ZMod (p ^ n)) (ht : IsUnit t) {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) :
    ∃ M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), (∀ i j, i < j → M i j = 0) ∧
      (∀ i, IsUnit (M i i)) ∧
      w883580.Cone.v896483 S n a (fun ω => w047857.w786356 t (Z ω)) =
        w883580.Cone.v896483 S n (a ∘ Fin.rev) fun ω => M.mulVec (Z ω) := by
  obtain ⟨T, w404670, w857782, hT⟩ := w932346 S ha hf (s := ((t.val : ℕ) : ℤ)) (s' := 0) (by simpa using ht) w512847
  refine ⟨T, w404670, w857782, ?_⟩
  simp only [w047857.w085783, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_zero, w502178] at hT
  exact hT

theorem w303263 (S : w911996 D) {n r : ℕ} {σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] [DecidableEq B]
    (e : σ ≃ B × Fin (r + 1)) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ x, w883580.w849085 n (a x))
    {E : w131897 → σ → ZMod (p ^ n)} (hE : w369767 E) :
    w883580.Cone.v896483 S n a E = w381257 Finset.univ fun b =>
      w883580.Cone.v896483 S n (fun i => a (e.symm (b, i))) fun ω i => E ω (e.symm (b, i)) := by
  obtain ⟨ℒ, hfl, hmem, -, -⟩ := S.w500293 (n := n) (E := fun x ω => E ω x) hE
  unfold w883580.Cone.v896483
  rw [← Finset.map_univ_equiv e.symm, w368836.w200271 hfl, ← Finset.univ_product_univ,
    w883580.Cone.w231364.w886462 hfl]
  all_goals first
    | rfl
    | (intro q; exact hmem _ _ (w883580.Cone.w616143 _ (ha _)))
    | (intro q _; exact hmem _ _ (w883580.Cone.w616143 _ (ha _)))

end w920300.v493898.w435966.w766389

namespace w920300.v493898.w435966

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466 w766389

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w877538 (w : w178017 L) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} {ν Θ : Type} [Fintype ν]
    [DecidableEq ν] [Fintype Θ] (A : ν → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ κ, w047857.w192414 n (A κ))
    (w764736 : ∀ κ, w047857.w518834 (P : ℕ) (A κ)) (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (τ : L ≃ₐ[ℚ] L)
    (hs : ∀ τ', τ' ≠ τ → IsUnit (s τ - s τ'))
    (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)) (T : w131897 → Θ)
    (ψ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ZMod ((P : ℕ) ^ n))
    (w601808 : w369767 (v908891 (fun o i => F i o) T)) :
    ∃ (u : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
      (φ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
        ZMod ((P : ℕ) ^ n)),
      (∀ i t (Y Y' : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
        (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') ∧
      w855193 w P n A (fun _ => s τ)
          (fun y o => w047857.w786356 (-s y.2) (fun i => F ((i, y.1.1), y.2) o + ψ ((i, y.1.1), y.2) (T o)) y.1.2) =
        w.v886128.v896483 P n (fun x => A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1))
          (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F x o + φ x (T o) fun j => F j o) := by
  classical
  haveI := (w.v886128.core P).dense
  obtain ⟨G, w281082⟩ : ∃ G : w131897 → (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n),
      G = fun o j => F j o + ψ j (T o) := ⟨_, rfl⟩
  have hG : w369767 G := by
    obtain ⟨hF, -, w418712⟩ := w250976.mp w601808
    have h := (Indep.w381272 hF w418712 fun t => Equiv.addRight fun j => ψ j t).1
    have e : (fun ω => (Equiv.addRight fun j => ψ j (T ω)) fun i => F i ω) = G := by
      funext ω j
      simp [w281082]
    exact (congrArg w369767 e).mp h
  have w465220 : ∀ b : ν × (L ≃ₐ[ℚ] L), ∃ M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod ((P : ℕ) ^ n)),
      (∀ i j, i < j → M i j = 0) ∧ (∀ i, IsUnit (M i i)) ∧
      w883580.Cone.v896483 (w.v886128.sys P h7) n (A b.1) (fun ω => w047857.w786356 (s τ - s b.2) fun i => G ω ((i, b.1), b.2)) =
        w883580.Cone.v896483 (w.v886128.sys P h7) n (fun i => A b.1 (if b.2 = τ then i else Fin.rev i))
          fun ω => M.mulVec fun i => G ω ((i, b.1), b.2) := by
    intro b
    have w512847 : w369767 fun ω (i : Fin (r + 1)) => G ω ((i, b.1), b.2) := by
      let f : ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →+ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
        { toFun := fun g i => g ((i, b.1), b.2), map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hf : Function.Surjective f := fun g => ⟨fun j => g j.1.1, rfl⟩
      exact hG.comp (w904530 f hf)
    by_cases hb : b.2 = τ
    · refine ⟨1, fun i j hij => Matrix.one_apply_ne hij.ne, fun i => by simp, ?_⟩
      simp only [hb, sub_self, ↓reduceIte, w502178, Matrix.one_mulVec]
    · obtain ⟨M, h0, h1, hM⟩ := w896122 (w.v886128.sys P h7) (hA b.1) (w764736 b.1) (s τ - s b.2) (hs b.2 hb) w512847
      refine ⟨M, h0, h1, ?_⟩
      simpa only [hb, ↓reduceIte, Function.comp_def] using hM
  choose M w646646 hM1 w775561 using w465220
  have w584815 : ∀ b, IsUnit (M b).det := fun b => by
    rw [Matrix.det_of_isLowerTriangular _ fun ⦃i j⦄ hij => w646646 b i j hij]
    exact IsUnit.prod_univ_iff.mpr (hM1 b)
  have w908846 : ∀ ω (x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)),
      (M (w299598 r ν _ x).1).mulVec (fun i => G ω ((w299598 r ν _).symm ((w299598 r ν _ x).1, i)))
          (w299598 r ν _ x).2 =
        ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x ω +
          ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) ω else 0) +
            ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T ω)) := by
    rintro ω ⟨⟨i, κ⟩, τ'⟩
    have w075897 : (fun i' => G ω ((i', κ), τ')) = (fun i' => F ((i', κ), τ') ω) + fun i' => ψ ((i', κ), τ') (T ω) := by
      funext i'
      simp [w281082]
    show (M (κ, τ')).mulVec (fun i' => G ω ((i', κ), τ')) i =
      ((hM1 (κ, τ') i).unit : ZMod ((P : ℕ) ^ n)) * F ((i, κ), τ') ω +
        ((∑ j, if j < i then M (κ, τ') i j * F ((j, κ), τ') ω else 0) + ∑ j, M (κ, τ') i j * ψ ((j, κ), τ') (T ω))
    rw [w075897, w637126 _ (w646646 _), IsUnit.unit_spec]
  have hV : w369767 fun o (y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      w047857.w786356 (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2 :=
    w803189 (w299598 r ν _) (w276425 r ν _) (fun b => w047857.w846005 r (s τ - s b.2))
      (fun b => Matrix.isUnit_det_of_right_inverse (B := w047857.w846005 r (-(s τ - s b.2)))
        (by rw [w047857.w700195, add_neg_cancel, w047857.w582252])) hG
  have hW : w369767 fun o (x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)) =>
      ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x o +
        ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) o else 0) +
          ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T o)) :=
    (congrArg w369767 (funext fun o => funext fun x => w908846 o x)).mp
      (w803189 (w299598 r ν _) (w299598 r ν _) M w584815 hG)
  have key : w883580.Cone.v896483 (w.v886128.sys P h7) n (fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2)
        (fun o y => w047857.w786356 (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2) =
      w883580.Cone.v896483 (w.v886128.sys P h7) n
        (fun x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) => A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1))
        (fun o x => ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x o +
          ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) o else 0) +
            ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T o))) := by
    rw [w303263 (a := fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2) _ (w276425 r ν _)
        (fun y => hA y.1.1 y.1.2) hV,
      w303263 (a := fun x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) =>
        A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1)) _ (w299598 r ν _) (fun x => hA _ _) hW]
    congr 1
    funext ⟨κ, τ'⟩
    refine (w775561 (κ, τ')).trans
      (congrArg (w883580.Cone.v896483 (w.v886128.sys P h7) n _) (funext fun ω => funext fun i => ?_))
    exact w908846 ω ((i, κ), τ')
  refine ⟨fun x => (hM1 (x.1.2, x.2) x.1.1).unit, fun x t Y =>
    (∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * Y ((j, x.1.2), x.2) else 0) +
      ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) t, ?_, ?_⟩
  · intro x t Y Y' hY
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
    split_ifs with hj
    · rw [hY ((j, x.1.2), x.2) hj]
    · rfl
  · have e1 : w855193 w P n A (fun _ => s τ)
        (fun y o => w047857.w786356 (-s y.2) (fun i => F ((i, y.1.1), y.2) o + ψ ((i, y.1.1), y.2) (T o)) y.1.2) =
        (w.v886128.core P).v133105 (w883580.Cone.v896483 (w.v886128.sys P h7) n
          (fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2)
          fun o y => w047857.w786356 (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2) := by
      unfold w855193
      rw [w883580.w178017.w220655 w.v886128 P h7]
      congr 2
      funext o y
      rw [w281082, sub_eq_add_neg, ← w789858]
    rw [e1, w883580.w178017.w220655 w.v886128 P h7]
    exact congrArg _ key

end w920300.v493898.w435966
