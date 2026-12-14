import Mathlib
import R.M92452
import R.M94334
import R.M25534
import R.M61719
import R.M29553
import R.M10459
import R.M91027
import R.M49707
import R.M56247
import R.M23342
import R.M10244
import R.M51575
import R.M76172
import R.M87560
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w732713 (X : Scheme.{u}) (E : List X.IdealSheafData) :
    E.map (fun D => D.comap (𝟙 X)) = E := by
  induction E with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, Scheme.IdealSheafData.comap_id, ih]

theorem w096565 {X : Scheme.{u}} (E₁ E₂ : List X.IdealSheafData) (j₁ j₂ : ℕ)
    (hj₁ : j₁ < E₁.length) (hj₂ : j₂ < E₂.length)
    (heq : E₁.get ⟨j₁, hj₁⟩ = E₂.get ⟨j₂, hj₂⟩) :
    E₂.get ⟨j₂, hj₂⟩ = (E₁.get ⟨j₁, hj₁⟩).comap (𝟙 X) := by
  rw [Scheme.IdealSheafData.comap_id, heq]

private theorem w787765 {X : Scheme.{u}} {A B : X.IdealSheafData} (h : A = B) :
    A = B.comap (𝟙 X) := by
  rw [Scheme.IdealSheafData.comap_id]; exact h

private theorem w361396 {X : Scheme.{u}} {A B : List X.IdealSheafData}
    (h : w933046.w189128 A B) :
    w933046.w189128 A (B.map fun D => D.comap (𝟙 X)) := by
  rw [w732713]; exact h

private theorem w175386 {X : Scheme.{u}} (E₁ : List X.IdealSheafData)
    (D : X.IdealSheafData) (E₂ : List X.IdealSheafData)
    (h : E₁.length < (E₁ ++ D :: E₂).length) :
    (E₁ ++ D :: E₂).get ⟨E₁.length, h⟩ = D := by
  induction E₁ with
  | nil => rfl
  | cons a l ih => exact ih _

private theorem w129716 {X : Scheme.{u}} (E₁ : List X.IdealSheafData)
    (D : X.IdealSheafData) (E₂ : List X.IdealSheafData) :
    (E₁ ++ D :: E₂).eraseIdx E₁.length = E₁ ++ E₂ := by
  induction E₁ with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem w909712 {X : Scheme.{u}} (A B : w129261 X)
    (h : w095652 (𝟙 X) A B) : A.v472058 B := by
  unfold w095652 at h
  obtain ⟨hlen, σ, h0, hpb, hc⟩ := h
  have hiso : ∀ (i : ℕ) (hi : i ≤ A.length), IsIso (σ i hi) := by
    intro i
    induction i with
    | zero =>
        intro hi
        have hh : σ 0 hi = A.isoZero.hom ≫ B.isoZero.inv := by
          rw [Iso.eq_comp_inv]
          simpa using h0
        rw [hh]
        infer_instance
    | succ k ih =>
        intro hi
        have hk : k < A.length := hi
        exact (hpb k hk).isIso_fst_of_isIso (ih (le_of_lt hk))
  unfold w129261.v472058
  exact ⟨hlen, fun i hi => @asIso Scheme _ _ _ (σ i hi) (hiso i hi), by simpa using h0,
    fun i hi => (hpb i hi).w, fun i hi => (hc i hi).symm⟩

namespace w027093

theorem w815311 (T : w933046.{u})
    (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ)
    (hj₂ : j₂ < L₂.length) (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩) :
    w411115 (T.w430183 L₁) j₁ hj₁ = w411115 (T.w430183 L₂) j₂ hj₂ := by
  rw [w883702 (T.w430183 L₁) j₁ hj₁,
    w883702 (T.w430183 L₂) j₂ hj₂]
  show w977266 T.ideal T.mult (L₁.get ⟨j₁, hj₁⟩)
      = w977266 T.ideal T.mult (L₂.get ⟨j₂, hj₂⟩)
  rw [heq]

structure w041423 : Prop where
  w694140 : ∀ X : Scheme.{u}, AlgebraicGeometry.Smooth (𝟙 X)
  surjective_id : ∀ X : Scheme.{u}, AlgebraicGeometry.Surjective (𝟙 X)
  w024880 :
    ∀ (T : w933046.{u}) (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ)
      (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      w006557 (T.w430183 L₂) j₂ hj₂ = w006557 (T.w430183 L₁) j₁ hj₁
  w651529 :
    ∀ (T : w933046.{u}) (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ)
      (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      w933046.w189128 (L₂.eraseIdx j₂) (L₁.eraseIdx j₁) →
      w933046.w189128
        (List.take (L₂.length - 1) ((w969189 (T.w430183 L₂) j₂ hj₂).eraseIdx j₂))
        (List.take (L₁.length - 1) ((w969189 (T.w430183 L₁) j₁ hj₁).eraseIdx j₁))

private theorem w964345 (n : ℕ) (L O : w015599.{u})
    (hL : w715467 (fun d => d < n) L O)
    (S : w933046.{u}) (j : ℕ) (hj : j < S.boundary.length)
    (I₀ : S.scheme.IdealSheafData) (E₀ : List S.scheme.IdealSheafData)
    (D' : S.scheme.IdealSheafData)
    (ψ : D'.subscheme ⟶ (w053637 S j hj I₀ E₀).scheme)
    [AlgebraicGeometry.Smooth ψ] [AlgebraicGeometry.Surjective ψ]
    (hq : ψ ≫ (w053637 S j hj I₀ E₀).w011900 = D'.subschemeι ≫ S.w011900)
    (I₀' : S.scheme.IdealSheafData) (F : List S.scheme.IdealSheafData)
    (w759487 : (I₀.comap (S.boundary.get ⟨j, hj⟩).subschemeι).comap ψ = I₀'.comap D'.subschemeι)
    (w550553 : w933046.w189128
      (List.map (fun w387423 => w387423.comap ψ)
        (List.map (fun w387423 => w387423.comap (S.boundary.get ⟨j, hj⟩).subschemeι)
          (List.take (S.boundary.length - 1) (E₀.eraseIdx j))))
      (List.map (fun w387423 => w387423.comap D'.subschemeι) F))
    (hV₁ : (w053637 S j hj I₀ E₀).v225906)
    (hd₁ : (w053637 S j hj I₀ E₀).dim < n)
    (hV₂ : (S.subst D'.subscheme (D'.subschemeι ≫ S.w011900) (I₀'.comap D'.subschemeι)
      (List.map (fun w387423 => w387423.comap D'.subschemeι) F)).v225906)
    (hd₂ : (S.subst D'.subscheme (D'.subschemeι ≫ S.w011900) (I₀'.comap D'.subschemeι)
      (List.map (fun w387423 => w387423.comap D'.subschemeι) F)).dim < n) :
    w095652 ψ
      (L (S.subst D'.subscheme (D'.subschemeι ≫ S.w011900) (I₀'.comap D'.subschemeι)
        (List.map (fun w387423 => w387423.comap D'.subschemeι) F))).tow129261
      (L (w053637 S j hj I₀ E₀)).tow129261 := by
  rw [← w759487] at hV₂ hd₂ ⊢
  have w796412 : w933046.w189128
      ((w053637 S j hj I₀ E₀).w140027 D'.subscheme
        (D'.subschemeι ≫ S.w011900) ψ).boundary
      (List.map (fun w387423 => w387423.comap D'.subschemeι) F) := w550553
  have w534393 : (((w053637 S j hj I₀ E₀).w140027 D'.subscheme
      (D'.subschemeι ≫ S.w011900) ψ).w430183
      (List.map (fun w387423 => w387423.comap D'.subschemeι) F)).v225906 := hV₂
  have w350140 : (((w053637 S j hj I₀ E₀).w140027 D'.subscheme
      (D'.subschemeι ≫ S.w011900) ψ).w430183
      (List.map (fun w387423 => w387423.comap D'.subschemeι) F)).dim < n := hd₂
  exact hL.w534293 (w053637 S j hj I₀ E₀) hV₁ hd₁ D'.subscheme
    (D'.subschemeι ≫ S.w011900) ψ hq (List.map (fun w387423 => w387423.comap D'.subschemeι) F)
    w796412 w534393 w350140

theorem w551275
    (hbc : w294255.{u}) (w800729 : w041423.{u})
    (n : ℕ) (L O : w015599.{u}) (hL : w715467 (fun d => d < n) L O)
    (T : w933046.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : T.scheme.IdealSheafData) (w384364 : List T.scheme.IdealSheafData)
    (hI : I₀' = I₀.comap (𝟙 T.scheme))
    (hE : w933046.w189128
      (List.take (L₂.length - 1) (w384364.eraseIdx j₂))
      (List.map (fun D => D.comap (𝟙 T.scheme))
        (List.take (L₁.length - 1) (E₀.eraseIdx j₁))))
    (hV₁ : (w053637 (T.w430183 L₁) j₁ hj₁ I₀ E₀).v225906)
    (hd₁ : (w053637 (T.w430183 L₁) j₁ hj₁ I₀ E₀).dim < n)
    (hV₂ : (w053637 (T.w430183 L₂) j₂ hj₂ I₀' w384364).v225906)
    (hd₂ : (w053637 (T.w430183 L₂) j₂ hj₂ I₀' w384364).dim < n) :
    w095652
      (w042161 (T.w430183 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) (w096565 L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (w053637 (T.w430183 L₂) j₂ hj₂ I₀' w384364)).tow129261
      (L (w053637 (T.w430183 L₁) j₁ hj₁ I₀ E₀)).tow129261 := by
  have hD : L₂.get ⟨j₂, hj₂⟩ = (L₁.get ⟨j₁, hj₁⟩).comap (𝟙 T.scheme) :=
    w096565 L₁ L₂ j₁ j₂ hj₁ hj₂ heq
  have w970555 : AlgebraicGeometry.Smooth (𝟙 T.scheme) := w800729.w694140 T.scheme
  have w926481 : AlgebraicGeometry.Surjective (𝟙 T.scheme) := w800729.surjective_id T.scheme
  have hsq := w366125 hbc (T.w430183 L₁) j₁ hj₁ I₀ E₀ T.scheme
    (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩) hD
  have w338294 : AlgebraicGeometry.Smooth
      (w042161 (T.w430183 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) :=
    hbc.w919925 T.scheme T.scheme
      ((T.w430183 L₁).boundary.get ⟨j₁, hj₁⟩).subscheme (L₂.get ⟨j₂, hj₂⟩).subscheme
      ((T.w430183 L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι (L₂.get ⟨j₂, hj₂⟩).subschemeι
      (𝟙 T.scheme)
      (w042161 (T.w430183 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) hsq.flip w970555
  have hsur : AlgebraicGeometry.Surjective
      (w042161 (T.w430183 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) :=
    @w793215 T.scheme T.scheme
      ((T.w430183 L₁).boundary.get ⟨j₁, hj₁⟩).subscheme (L₂.get ⟨j₂, hj₂⟩).subscheme
      ((T.w430183 L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι (L₂.get ⟨j₂, hj₂⟩).subschemeι
      (𝟙 T.scheme)
      (w042161 (T.w430183 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) w926481 hsq.flip
  have hw : (w042161 (T.w430183 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) ≫ ((T.w430183 L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι := by
    simpa using hsq.w
  have h2 : ((w042161 (T.w430183 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) ≫ ((T.w430183 L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι)
        ≫ (T.w430183 L₁).w011900
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι ≫ (T.w430183 L₁).w011900 :=
    congrArg (fun f => f ≫ (T.w430183 L₁).w011900) hw
  have hq : (w042161 (T.w430183 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) ≫ (w053637 (T.w430183 L₁) j₁ hj₁ I₀ E₀).w011900
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι ≫ (T.w430183 L₁).w011900 :=
    (Category.assoc _ _ _).symm.trans h2
  refine @w964345 n L O hL (T.w430183 L₁) j₁ hj₁ I₀ E₀
    (L₂.get ⟨j₂, hj₂⟩)
    (w042161 (T.w430183 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) w338294 hsur hq I₀'
    (List.take (L₂.length - 1) (w384364.eraseIdx j₂)) ?_ ?_ hV₁ hd₁ hV₂ hd₂
  · rw [hI]
    exact w735625 (𝟙 T.scheme) ((T.w430183 L₁).boundary.get ⟨j₁, hj₁⟩)
      (L₂.get ⟨j₂, hj₂⟩) hD I₀
  · exact (w728584 (𝟙 T.scheme)
      ((T.w430183 L₁).boundary.get ⟨j₁, hj₁⟩) (L₂.get ⟨j₂, hj₂⟩) hD
      (List.take (L₁.length - 1) (E₀.eraseIdx j₁))
      (List.take (L₂.length - 1) (w384364.eraseIdx j₂)) hE).symm

theorem w504686
    (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (n : ℕ) (L O : w015599.{u}) (hL : w715467 (fun d => d < n) L O)
    (hbc : w294255.{u}) (w800729 : w041423.{u})
    (T : w933046.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (w550553 : w933046.w189128 (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.w430183 L₁).v225906)
    (w913062 : (T.w430183 L₁).dim ≤ n)
    (w465270 : (T.w430183 L₁).w498137)
    (w426836 : (T.w430183 L₁).w634298 hV₁.w921582)
    (w776538 : (w185976 (T.w430183 L₁).ideal (T.w430183 L₁).mult).Nonempty)
    (hV₂ : (T.w430183 L₂).v225906)
    (w966462 : (T.w430183 L₂).dim ≤ n)
    (w502098 : (T.w430183 L₂).w498137)
    (w854143 : (T.w430183 L₂).w634298 hV₂.w921582)
    (w932684 : (w185976 (T.w430183 L₂).ideal (T.w430183 L₂).mult).Nonempty)
    (w512847 : w411115 (T.w430183 L₁) j₁ hj₁ = ⊤) :
    w095652
      (w042161 (T.w430183 L₁) j₁ hj₁ (w411859 (T.w430183 L₁))
        (w207566 (T.w430183 L₁)) T.scheme (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩)
        (w096565 L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (w838976 (T.w430183 L₂) j₂ hj₂)).tow129261
      (L (w838976 (T.w430183 L₁) j₁ hj₁)).tow129261 := by
  have w369588 : w411115 (T.w430183 L₂) j₂ hj₂ = ⊤ := by
    rw [← w815311 T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
    exact w512847
  have w680405 : (L₁.eraseIdx j₁).length = L₁.length - 1 := by
    simp [List.length_eraseIdx, hj₁]
  have w266540 : (L₂.eraseIdx j₂).length = L₂.length - 1 := by
    simp [List.length_eraseIdx, hj₂]
  have ht₁ : List.take (L₁.length - 1) (L₁.eraseIdx j₁) = L₁.eraseIdx j₁ := by
    rw [← w680405]; simp
  have ht₂ : List.take (L₂.length - 1) (L₂.eraseIdx j₂) = L₂.eraseIdx j₂ := by
    rw [← w266540]; simp
  have hI : w411859 (T.w430183 L₂)
      = (w411859 (T.w430183 L₁)).comap (𝟙 T.scheme) :=
    (Scheme.IdealSheafData.comap_id _).symm
  have hE : w933046.w189128
      (List.take (L₂.length - 1) ((w207566 (T.w430183 L₂)).eraseIdx j₂))
      (List.map (fun D => D.comap (𝟙 T.scheme))
        (List.take (L₁.length - 1) ((w207566 (T.w430183 L₁)).eraseIdx j₁))) := by
    rw [w367353 (T.w430183 L₂), w367353 (T.w430183 L₁)]
    show w933046.w189128 (List.take (L₂.length - 1) (L₂.eraseIdx j₂))
        (List.map (fun D => D.comap (𝟙 T.scheme)) (List.take (L₁.length - 1) (L₁.eraseIdx j₁)))
    rw [ht₁, ht₂, w732713]
    exact w550553
  have w814983 : (w838976 (T.w430183 L₁) j₁ hj₁).v225906 :=
    w828552.w817081 (T.w430183 L₁) hV₁ w465270 w426836 j₁ hj₁ w512847
  have w245832 : (w838976 (T.w430183 L₂) j₂ hj₂).v225906 :=
    w828552.w817081 (T.w430183 L₂) hV₂ w502098 w854143 j₂ hj₂ w369588
  have hda : (w838976 (T.w430183 L₁) j₁ hj₁).dim < n :=
    lt_of_lt_of_le (w828552.w206568 (T.w430183 L₁) hV₁ w776538 j₁ hj₁
      (w411859 (T.w430183 L₁)) (w207566 (T.w430183 L₁))) w913062
  have hdb : (w838976 (T.w430183 L₂) j₂ hj₂).dim < n :=
    lt_of_lt_of_le (w828552.w206568 (T.w430183 L₂) hV₂ w932684 j₂ hj₂
      (w411859 (T.w430183 L₂)) (w207566 (T.w430183 L₂))) w966462
  exact w551275 hbc w800729 n L O hL T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    (w411859 (T.w430183 L₁)) (w207566 (T.w430183 L₁))
    (w411859 (T.w430183 L₂)) (w207566 (T.w430183 L₂))
    hI hE w814983 hda w245832 hdb

theorem w762414
    (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (n : ℕ) (L O : w015599.{u}) (hL : w715467 (fun d => d < n) L O)
    (hbc : w294255.{u}) (w800729 : w041423.{u})
    (T : w933046.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (w550553 : w933046.w189128 (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.w430183 L₁).v225906)
    (w913062 : (T.w430183 L₁).dim ≤ n)
    (w465270 : (T.w430183 L₁).w498137)
    (w426836 : (T.w430183 L₁).w634298 hV₁.w921582)
    (w776538 : (w185976 (T.w430183 L₁).ideal (T.w430183 L₁).mult).Nonempty)
    (hV₂ : (T.w430183 L₂).v225906)
    (w966462 : (T.w430183 L₂).dim ≤ n)
    (w502098 : (T.w430183 L₂).w498137)
    (w854143 : (T.w430183 L₂).w634298 hV₂.w921582)
    (w932684 : (w185976 (T.w430183 L₂).ideal (T.w430183 L₂).mult).Nonempty)
    (w512847 : w411115 (T.w430183 L₁) j₁ hj₁ ≠ ⊤) :
    w095652
      (w042161 (T.w430183 L₁) j₁ hj₁ (w006557 (T.w430183 L₁) j₁ hj₁)
        (w969189 (T.w430183 L₁) j₁ hj₁) T.scheme (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩)
        (w096565 L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (w410139 (T.w430183 L₂) j₂ hj₂)).tow129261
      (L (w410139 (T.w430183 L₁) j₁ hj₁)).tow129261 := by
  have w369588 : w411115 (T.w430183 L₂) j₂ hj₂ ≠ ⊤ := by
    rw [← w815311 T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
    exact w512847
  have hI := w787765 (w800729.w024880 T L₁ L₂ j₁ hj₁ j₂ hj₂ heq)
  have hE := w361396 (w800729.w651529 T L₁ L₂ j₁ hj₁ j₂ hj₂ heq w550553)
  have w814983 : (w410139 (T.w430183 L₁) j₁ hj₁).v225906 :=
    w828552.w550687 (T.w430183 L₁) hV₁ w465270 w426836 j₁ hj₁ w512847
  have w245832 : (w410139 (T.w430183 L₂) j₂ hj₂).v225906 :=
    w828552.w550687 (T.w430183 L₂) hV₂ w502098 w854143 j₂ hj₂ w369588
  have hda : (w410139 (T.w430183 L₁) j₁ hj₁).dim < n :=
    lt_of_lt_of_le (w828552.w206568 (T.w430183 L₁) hV₁ w776538 j₁ hj₁
      (w006557 (T.w430183 L₁) j₁ hj₁)
      (w969189 (T.w430183 L₁) j₁ hj₁)) w913062
  have hdb : (w410139 (T.w430183 L₂) j₂ hj₂).dim < n :=
    lt_of_lt_of_le (w828552.w206568 (T.w430183 L₂) hV₂ w932684 j₂ hj₂
      (w006557 (T.w430183 L₂) j₂ hj₂)
      (w969189 (T.w430183 L₂) j₂ hj₂)) w966462
  exact w551275 hbc w800729 n L O hL T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    (w006557 (T.w430183 L₁) j₁ hj₁) (w969189 (T.w430183 L₁) j₁ hj₁)
    (w006557 (T.w430183 L₂) j₂ hj₂) (w969189 (T.w430183 L₂) j₂ hj₂)
    hI hE w814983 hda w245832 hdb

structure w569972 (hres : w818840.{u}) (n : ℕ)
    (L : w015599.{u}) : Prop where
  w134581 :
    ∀ (T : w933046.{u}) (hV : T.v225906) (w131722 : T.dim ≤ n) (w119559 : T.w498137)
      (w207879 : T.w634298 hV.w921582) (L₁ L₂ : List T.scheme.IdealSheafData)
      (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      w933046.w189128 (L₂.eraseIdx j₂) (L₁.eraseIdx j₁) →
      (T.w430183 L₁).v225906 → (T.w430183 L₂).v225906 →
      w095652 (𝟙 T.scheme)
        (((w605563 hres).w645358 L j₂ (T.w430183 L₂)).tow129261)
        (((w605563 hres).w645358 L j₁ (T.w430183 L₁)).tow129261)

theorem w299394 (hres : w818840.{u}) (n : ℕ)
    (L : w015599.{u}) (w800729 : w569972 hres n L) :
    w516871 (fun d => d ≤ n) fun j => (w605563 hres).w645358 L j := by
  refine ⟨?_⟩
  intro T hdim hO hft w634891 E₁ E₂ E₁' E₂' D w237455 w729050 hV1 hV2
  have w034147 : E₁.length < (E₁ ++ D :: E₂).length := by simp
  have w369614 : E₁'.length < (E₁' ++ D :: E₂').length := by simp
  have w515234 : (E₁' ++ D :: E₂').get ⟨E₁'.length, w369614⟩
      = (E₁ ++ D :: E₂).get ⟨E₁.length, w034147⟩ := by
    rw [w175386, w175386]
  have hbe : w933046.w189128 ((E₁ ++ D :: E₂).eraseIdx E₁.length)
      ((E₁' ++ D :: E₂').eraseIdx E₁'.length) := by
    rw [w129716, w129716]
    exact w237455.v508423 w729050
  have w137697 := w800729.w134581 (T.w430183 (E₁' ++ D :: E₂')) hV2
    hdim hO w634891 (E₁' ++ D :: E₂') (E₁ ++ D :: E₂) E₁'.length w369614 E₁.length w034147
    w515234 hbe hV2 hV1
  exact w909712 _ _ w137697

end w027093

end w947660

end
