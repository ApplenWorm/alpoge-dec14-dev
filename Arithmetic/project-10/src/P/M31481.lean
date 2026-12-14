module
public import P.M42868
public import P.M43165
public import P.M83086

@[expose] public section

noncomputable section
namespace w439130.w966260.Loc.w809669
open Polynomial
open w024074 (w472122 w647938 w871254 w295810
  w727706 w048464 w839286)

section w499788
variable {B : Type} [CommRing B]

open Classical in
def w202358 (m a : B[X]) : B := if hm : m.Monic then (w852012 hm a).trace else 0

open Classical in
def w570157 (m a : B[X]) : B[X] := if hm : m.Monic then (w852012 hm a).charpoly else 0

theorem w161435 {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] [IsDomain R] (χ : B →+* R)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) :
    χ (w202358 m a) = ∑ i, a.eval₂ χ (ρ i) ∧ (w570157 m a).map χ = ∏ i, (X - C (a.eval₂ χ (ρ i))) := by
  rw [w202358, w570157, dif_pos hm, dif_pos hm]
  exact w511315 hm a χ ρ hρ hm'

theorem w217316 {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] (χ : B →+* R)
    (h : IsUnit (χ ((w570157 m a).coeff 0))) : IsCoprime (m.map χ) (a.map χ) := by
  rw [w570157, dif_pos hm] at h
  exact w652914 a (w456451 hm a) χ h

theorem w925443 (Φ : w925180 B) {m a : B[X]} (hm : m.Monic) {b : ℕ} (h₁ : Φ.v185148.F b m) (h₂ : Φ.v185148.F b a) :
    Φ.F (w925180.w759303 b) (w202358 m a) ∧ Φ.v185148.F (w925180.w759303 b) (w570157 m a) := by
  rw [w202358, w570157, dif_pos hm, dif_pos hm]
  exact ⟨Φ.w662753 hm h₁ h₂, Φ.w193299 hm h₁ h₂⟩

end w499788

section w838412
variable {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : w263970 B η ζ)

def w400868 (i : ζ) : B[X] := w570157 (𝒞.w646542 i) (𝒞.θ i)

def w078115 (i : ζ) : B[X] := (derivative (w400868 𝒞 i)).comp (𝒞.θ i)

variable (k₂ : ℕ)

def w665317 : B :=
  𝒞.D * 𝒞.vp * 𝒞.β * (w570157 𝒞.W (derivative 𝒞.W)).coeff 0 *
    (∏ i, (w570157 (𝒞.w646542 i) (derivative (𝒞.w646542 i))).coeff 0) *
    (∏ i, (w570157 (𝒞.w646542 i) (w078115 𝒞 i)).coeff 0) *
    (∏ i, (w570157 (𝒞.w646542 i) (𝒞.e' i)).coeff 0) * w202358 𝒞.W (𝒞.e ^ k₂)

theorem w304564 :
    𝒞.D ∣ w665317 𝒞 k₂ ∧ 𝒞.vp ∣ w665317 𝒞 k₂ ∧ 𝒞.β ∣ w665317 𝒞 k₂ ∧
      (w570157 𝒞.W (derivative 𝒞.W)).coeff 0 ∣ w665317 𝒞 k₂ ∧
      (∀ i, (w570157 (𝒞.w646542 i) (derivative (𝒞.w646542 i))).coeff 0 ∣ w665317 𝒞 k₂) ∧
      (∀ i, (w570157 (𝒞.w646542 i) (w078115 𝒞 i)).coeff 0 ∣ w665317 𝒞 k₂) ∧
      (∀ i, (w570157 (𝒞.w646542 i) (𝒞.e' i)).coeff 0 ∣ w665317 𝒞 k₂) ∧
      w202358 𝒞.W (𝒞.e ^ k₂) ∣ w665317 𝒞 k₂ := by
  unfold w665317
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, dvd_mul_left _ _⟩
  · exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _).mul_right _
  · exact (((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _
  · exact ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _

variable {𝒞 k₂} in
theorem w784948 (hW : 𝒞.W.Monic) (w917482 : ∀ i, (𝒞.w646542 i).Monic) {R : Type} [CommRing R] (χ : B →+* R)
    (hu : IsUnit (χ (w665317 𝒞 k₂))) :
    IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.w646542 i).map χ).Separable := by
  obtain ⟨h1, h2, -, h4, h5, -, -, -⟩ := w304564 𝒞 k₂
  have hd : ∀ x, x ∣ w665317 𝒞 k₂ → IsUnit (χ x) := fun x hx => isUnit_of_dvd_unit (map_dvd χ hx) hu
  refine ⟨hd _ h1, hd _ h2, ?_, fun i => ?_⟩
  · rw [separable_def, derivative_map]
    exact w217316 hW _ χ (hd _ h4)
  · rw [separable_def, derivative_map]
    exact w217316 (w917482 i) _ χ (hd _ (h5 i))

variable {𝒞 k₂} in
theorem w594501 (hW : 𝒞.W.Monic) (w917482 : ∀ i, (𝒞.w646542 i).Monic) {R : Type} [CommRing R] [IsDomain R]
    {χ : B →+* R} {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (S : 𝒞.w565168 χ A E) (hg : S.v893965 k₂) : χ (w665317 𝒞 k₂) ≠ 0 := by
  classical
  obtain ⟨w988487, w991681, w720465, w216018, ge, w775441⟩ := hg
  have h4 : χ ((w570157 𝒞.W (derivative 𝒞.W)).coeff 0) ≠ 0 :=
    w048464 χ (w161435 hW _ χ S.inj.1 S.w883369.1).2 fun a => by
      rw [w295810 χ S.w883369.1 a]
      exact w727706 S.inj.1 a
  have h5 : ∀ i, χ ((w570157 (𝒞.w646542 i) (derivative (𝒞.w646542 i))).coeff 0) ≠ 0 := fun i =>
    w048464 χ (w161435 (w917482 i) _ χ (S.inj.2 i) (S.w883369.2 i)).2 fun σ => by
      rw [w295810 χ (S.w883369.2 i) σ]
      exact w727706 (S.inj.2 i) σ
  have w911673 : ∀ i, χ ((w570157 (𝒞.w646542 i) (w078115 𝒞 i)).coeff 0) ≠ 0 := fun i =>
    w048464 χ (w161435 (w917482 i) _ χ (S.inj.2 i) (S.w883369.2 i)).2 fun σ => by
      have hd := w295810 χ (w161435 (w917482 i) (𝒞.θ i) χ (S.inj.2 i) (S.w883369.2 i)).2 σ
      rw [w078115, eval₂_comp]
      exact hd ▸ w727706 (w216018 i) σ
  have h7 : ∀ i, χ ((w570157 (𝒞.w646542 i) (𝒞.e' i)).coeff 0) ≠ 0 := fun i =>
    w048464 χ (w161435 (w917482 i) _ χ (S.inj.2 i) (S.w883369.2 i)).2 (ge i)
  have w376869 : χ (w202358 𝒞.W (𝒞.e ^ k₂)) ≠ 0 := by
    rw [(w161435 hW _ χ S.inj.1 S.w883369.1).1]
    simpa only [eval₂_pow] using w775441
  simp only [w665317, map_mul, map_prod]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero w988487 w991681) w720465) h4)
    (Finset.prod_ne_zero_iff.2 fun i _ => h5 i)) (Finset.prod_ne_zero_iff.2 fun i _ => w911673 i))
    (Finset.prod_ne_zero_iff.2 fun i _ => h7 i)) w376869

abbrev w777978 : Type := Localization.Away (w665317 𝒞 k₂)

def w889634 (x : B) : w777978 𝒞 k₂ := Ring.inverse (algebraMap B (w777978 𝒞 k₂) x)

def w351662 (m a : B[X]) : (w777978 𝒞 k₂)[X] :=
  C (-w889634 𝒞 k₂ ((w570157 m a).coeff 0)) *
    (divX ((w570157 m a).map (algebraMap B (w777978 𝒞 k₂)))).comp (a.map (algebraMap B (w777978 𝒞 k₂)))

variable (k₁ : ℕ)

def w382948 (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) : (w777978 𝒞 k₂)[X] :=
  𝒞.e.map (algebraMap B (w777978 𝒞 k₂)) *
    j.elim
      ![1, C (algebraMap B (w777978 𝒞 k₂) 𝒞.vp),
        C (w889634 𝒞 k₂ 𝒞.β * w889634 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * w889634 𝒞 k₂ 𝒞.D) *
          𝒞.be.map (algebraMap B (w777978 𝒞 k₂))]
      (Sum.elim (fun l => C (w889634 𝒞 k₂ 𝒞.D) * (𝒞.y l).map (algebraMap B (w777978 𝒞 k₂))) fun v =>
        ![((𝒞.θ v.2).comp (𝒞.w456816 v.2)).map (algebraMap B (w777978 𝒞 k₂)),
          C (algebraMap B (w777978 𝒞 k₂) 𝒞.vp) *
            (w351662 𝒞 k₂ (𝒞.w646542 v.2) (w078115 𝒞 v.2)).comp
              ((𝒞.w456816 v.2).map (algebraMap B (w777978 𝒞 k₂))),
          C (algebraMap B (w777978 𝒞 k₂) 𝒞.vp) *
            ((w351662 𝒞 k₂ (𝒞.w646542 v.2) (𝒞.e' v.2)).comp ((𝒞.w456816 v.2).map (algebraMap B (w777978 𝒞 k₂))) *
              (w351662 𝒞 k₂ (𝒞.w646542 v.2) (w078115 𝒞 v.2)).comp
                ((𝒞.w456816 v.2).map (algebraMap B (w777978 𝒞 k₂))))] v.1)

def w963393 {R : Type} [CommRing R] {χ : B →+* R} (φ : w777978 𝒞 k₂ →+* R) {A : Type} {E : ζ → Type}
    [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.w565168 χ A E) : w189047 R η ζ A E where
  s := S.s
  w456816 i σ := (𝒞.θ i).eval₂ χ (S.ρ i σ)
  ep' i σ := (𝒞.e' i).eval₂ χ (S.ρ i σ)
  z i σ := φ (w889634 𝒞 k₂ 𝒞.D) * (𝒞.w476996 i).eval₂ χ (S.ρ i σ)
  f670928 a := 𝒞.e.eval₂ χ (S.Θ a)
  be a := φ (w889634 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  w705934 a := φ (w889634 𝒞 k₂ 𝒞.β * w889634 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * w889634 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  y j a := φ (w889634 𝒞 k₂ 𝒞.D) * (𝒞.y j).eval₂ χ (S.Θ a)
  ia i a := χ 𝒞.vp * (w351662 𝒞 k₂ (𝒞.w646542 i) (w078115 𝒞 i)).eval₂ φ (S.ρ i (S.s i a))
  ib i a := χ 𝒞.vp * ((w351662 𝒞 k₂ (𝒞.w646542 i) (𝒞.e' i)).eval₂ φ (S.ρ i (S.s i a)) *
    (w351662 𝒞 k₂ (𝒞.w646542 i) (w078115 𝒞 i)).eval₂ φ (S.ρ i (S.s i a)))
  vp := χ 𝒞.vp
  β := χ 𝒞.β
  w733006 := χ 𝒞.vp * φ (w889634 𝒞 k₂ (w202358 𝒞.W (𝒞.e ^ k₂)))

abbrev w573224 (η ζ : Type) (d e : ℕ) : Type :=
  Unit ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) × Fin (e + 2)) ⊕
    ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) → Fin e)

def w089546 (i : ζ) (u : w777978 𝒞 k₂) (a : B[X]) (k : ℕ) : w777978 𝒞 k₂ :=
  ∑ j ∈ Finset.range ((w400868 𝒞 i).natDegree + 1),
    if k < j then algebraMap B (w777978 𝒞 k₂) ((w400868 𝒞 i).coeff j) *
      (u * algebraMap B (w777978 𝒞 k₂) (w202358 (𝒞.w646542 i) (a * 𝒞.θ i ^ (j - 1 - k)))) else 0

def w715416 : w573224 η ζ (∑ i, (𝒞.w646542 i).natDegree) 𝒞.W.natDegree → w777978 𝒞 k₂ :=
  Sum.elim (fun _ => algebraMap B (w777978 𝒞 k₂) 𝒞.vp * w889634 𝒞 k₂ (w202358 𝒞.W (𝒞.e ^ k₂))) <|
  Sum.elim (fun x => algebraMap B (w777978 𝒞 k₂) ((w400868 𝒞 x.1).coeff x.2)) <|
  Sum.elim (fun x => w089546 𝒞 k₂ x.1 1 (𝒞.e' x.1) x.2) <|
  Sum.elim (fun x => w089546 𝒞 k₂ x.1 (w889634 𝒞 k₂ 𝒞.D) (𝒞.e' x.1 * 𝒞.w476996 x.1) x.2) <|
  Sum.elim (fun x => (w570157 (𝒞.W.map (algebraMap B (w777978 𝒞 k₂))) (w382948 𝒞 k₂ k₁ x.1)).coeff x.2)
    fun μ => w202358 (𝒞.W.map (algebraMap B (w777978 𝒞 k₂))) (∏ j, w382948 𝒞 k₂ k₁ j ^ (μ j : ℕ))

section Point
variable {𝒞 k₂} {R : Type} [CommRing R] [IsDomain R] {χ : B →+* R} {φ : w777978 𝒞 k₂ →+* R}
  (hφ : φ.comp (algebraMap B (w777978 𝒞 k₂)) = χ)
include hφ

theorem w774427 (x : B) : φ (algebraMap B (w777978 𝒞 k₂) x) = χ x := by
  rw [← hφ, RingHom.comp_apply]

theorem w560092 {x : B} (hx : x ∣ w665317 𝒞 k₂) : φ (w889634 𝒞 k₂ x) * χ x = 1 := by
  have hu : IsUnit (algebraMap B (w777978 𝒞 k₂) x) :=
    isUnit_of_dvd_unit (map_dvd _ hx) (IsLocalization.Away.algebraMap_isUnit _)
  rw [← w774427 hφ, ← map_mul, w889634, Ring.inverse_mul_cancel _ hu, map_one]

theorem w958040 {m : B[X]} (hm : m.Monic) (a : B[X]) (hd : (w570157 m a).coeff 0 ∣ w665317 𝒞 k₂)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) (σ : ι) :
    (w351662 𝒞 k₂ m a).eval₂ φ (ρ σ) * a.eval₂ χ (ρ σ) = 1 := by
  have hx : IsUnit (algebraMap B (w777978 𝒞 k₂) ((w570157 m a).coeff 0)) :=
    isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.Away.algebraMap_isUnit _)
  have hz : eval₂ χ (a.eval₂ χ (ρ σ)) (w570157 m a) = 0 := by
    rw [← eval_map, (w161435 hm a χ hρ hm').2, eval_prod]
    exact Finset.prod_eq_zero (f := fun τ => eval (a.eval₂ χ (ρ σ)) (X - C (a.eval₂ χ (ρ τ))))
      (Finset.mem_univ σ) (by simp)
  have key := w647938 φ ((w570157 m a).map (algebraMap B (w777978 𝒞 k₂)))
    (a.map (algebraMap B (w777978 𝒞 k₂))) (u := w889634 𝒞 k₂ ((w570157 m a).coeff 0))
    (by rw [coeff_map, w889634, Ring.inverse_mul_cancel _ hx]) (x := ρ σ)
    (by rw [eval₂_map, eval₂_map, hφ, hz])
  rw [eval₂_map, hφ] at key
  exact key


theorem w604515 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.w565168 χ A E) :
    S.w077896 (w963393 𝒞 k₂ k₁ φ S) := by
  have hD := w560092 hφ (w304564 𝒞 k₂).1
  refine ⟨rfl, rfl, rfl, fun i σ => ⟨rfl, rfl, ?_⟩, fun a => ⟨rfl, ?_, fun j => ?_⟩⟩ <;>
    simp only [w963393] <;> rw [← mul_assoc, mul_comm (χ 𝒞.D), hD, one_mul]

theorem w789739 (w917482 : ∀ i, (𝒞.w646542 i).Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (S : 𝒞.w565168 χ A E) (i : ζ) (σ : E i) :
    (w963393 𝒞 k₂ k₁ φ S).g' i σ = (w078115 𝒞 i).eval₂ χ (S.ρ i σ) := by
  have hd := w295810 χ (w161435 (w917482 i) (𝒞.θ i) χ (S.inj.2 i) (S.w883369.2 i)).2 σ
  rw [w078115, eval₂_comp]
  exact hd.symm

theorem w534852 (hW : 𝒞.W.Monic) (w917482 : ∀ i, (𝒞.w646542 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.w565168 χ A E) : (w963393 𝒞 k₂ k₁ φ S).v364617 k₁ k₂ := by
  obtain ⟨hD, w573381, hβ, -, -, hθ, he, w592256⟩ := w304564 𝒞 k₂
  have hD' := w560092 hφ hD
  have hv' := w560092 hφ w573381
  have hβ' := w560092 hφ hβ
  have w046262 := w560092 hφ w592256
  have w182117 : (φ (w889634 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1) = 1 := by rw [hv', one_pow]
  have w456038 : ∀ {w u y : R}, u * y = 1 → w * u * y = w := fun h => by rw [mul_assoc, h, mul_one]
  have w475049 : ∀ {w u v x y : R}, u * x = 1 → v * y = 1 → w * (u * v) * (x * y) = w := fun {w u v x y} h1 h2 => by
    linear_combination (w * v * y) * h1 + w * h2
  refine ⟨fun i a => ⟨?_, ?_⟩, fun a => ?_, ?_⟩
  · rw [w789739 k₁ hφ w917482]
    exact w456038 (w958040 hφ (w917482 i) _ (hθ i) (S.inj.2 i) (S.w883369.2 i) (S.s i a))
  · rw [w789739 k₁ hφ w917482]
    exact w475049 (w958040 hφ (w917482 i) _ (he i) (S.inj.2 i) (S.w883369.2 i) (S.s i a))
      (w958040 hφ (w917482 i) _ (hθ i) (S.inj.2 i) (S.w883369.2 i) (S.s i a))
  · simp only [w963393, map_mul, map_pow]
    linear_combination (φ (w889634 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a) *
      (φ (w889634 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1)) * hβ' + (φ (w889634 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)) * w182117
  · have hs : ∑ a, (w963393 𝒞 k₂ k₁ φ S).f670928 a ^ k₂ = χ (w202358 𝒞.W (𝒞.e ^ k₂)) := by
      rw [(w161435 hW _ χ S.inj.1 S.w883369.1).1]
      simp only [w963393, eval₂_pow]
    rw [hs]
    exact w456038 w046262

theorem w048650 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.w565168 χ A E)
    (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (a : A) :
    (w963393 𝒞 k₂ k₁ φ S).w580876 j a = (w382948 𝒞 k₂ k₁ j).eval₂ φ (S.Θ a) := by
  have h' := w774427 hφ
  rcases j with f | l | ⟨f, i⟩
  · fin_cases f <;>
      simp [w189047.w580876, w382948, w963393, eval₂_map, eval₂_mul, eval₂_pow, eval₂_C, hφ, h', -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] <;> ring
  · simp [w189047.w580876, w382948, w963393, eval₂_map, hφ, h']
  · fin_cases f <;> simp [w189047.w580876, w382948, w963393, eval₂_map, eval₂_comp, hφ, h', S.w456816]

theorem w570025 (w917482 : ∀ i, (𝒞.w646542 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] (S : 𝒞.w565168 χ A E) (i : ζ) (k : ℕ) :
    φ (algebraMap B (w777978 𝒞 k₂) ((w400868 𝒞 i).coeff k)) =
      (∏ σ, (X - C ((w963393 𝒞 k₂ k₁ φ S).w456816 i σ))).coeff k := by
  rw [w774427 hφ, ← coeff_map]
  exact congrArg (coeff · k) (w161435 (w917482 i) (𝒞.θ i) χ (S.inj.2 i) (S.w883369.2 i)).2

theorem w339710 (w917482 : ∀ i, (𝒞.w646542 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.w565168 χ A E) (i : ζ) (u : w777978 𝒞 k₂) (a : B[X])
    (b : E i → R) (hb : ∀ σ, b σ = φ u * a.eval₂ χ (S.ρ i σ)) (k : ℕ) :
    φ (w089546 𝒞 k₂ i u a k) = ((w963393 𝒞 k₂ k₁ φ S).w891608 i b).coeff k := by
  have h' := w774427 hφ
  have hG : (w400868 𝒞 i).map χ = ∏ τ, (X - C ((w963393 𝒞 k₂ k₁ φ S).w456816 i τ)) :=
    (w161435 (w917482 i) (𝒞.θ i) χ (S.inj.2 i) (S.w883369.2 i)).2
  have hn : (∏ τ, (X - C ((w963393 𝒞 k₂ k₁ φ S).w456816 i τ))).natDegree <
      (w400868 𝒞 i).natDegree + 1 := by
    rw [← hG]
    exact Nat.lt_succ_of_le natDegree_map_le
  rw [w189047.w891608, w472122 _ _ hn, w089546, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte, map_mul, h', ← hG, coeff_map, Finset.mul_sum, hb,
      (w161435 (w917482 i) (a * 𝒞.θ i ^ (j - 1 - k)) χ (S.inj.2 i) (S.w883369.2 i)).1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [w963393, eval₂_mul, eval₂_pow]
    ring
  · simp only [h, ↓reduceIte, map_zero]

theorem w626299 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.w565168 χ A E) :
    (𝒞.W.map (algebraMap B (w777978 𝒞 k₂))).map φ = ∏ a, (X - C (S.Θ a)) := by
  rw [map_map, hφ, S.w883369.1]

theorem w833107 (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.w565168 χ A E) (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (k : ℕ) :
    φ ((w570157 (𝒞.W.map (algebraMap B (w777978 𝒞 k₂))) (w382948 𝒞 k₂ k₁ j)).coeff k) =
      (∏ a, (X - C ((w963393 𝒞 k₂ k₁ φ S).w580876 j a))).coeff k := by
  rw [← coeff_map, (w161435 (hW.map _) (w382948 𝒞 k₂ k₁ j) φ S.inj.1 (w626299 hφ S)).2]
  simp only [w048650 k₁ hφ S]

theorem w996275 (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.w565168 χ A E) (μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ) :
    φ (w202358 (𝒞.W.map (algebraMap B (w777978 𝒞 k₂))) (∏ j, w382948 𝒞 k₂ k₁ j ^ μ j)) =
      ∑ a, ∏ j, (w963393 𝒞 k₂ k₁ φ S).w580876 j a ^ μ j := by
  rw [(w161435 (hW.map _) _ φ S.inj.1 (w626299 hφ S)).1]
  simp only [eval₂_finset_prod, eval₂_pow, w048650 k₁ hφ S]

theorem w209383 (hW : 𝒞.W.Monic) (w917482 : ∀ i, (𝒞.w646542 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.w565168 χ A E) :
    Set.range (fun x => φ (w715416 𝒞 k₂ k₁ x)) = (w963393 𝒞 k₂ k₁ φ S).w382262 := by
  have w929975 : Fintype.card A = 𝒞.W.natDegree := by
    rw [← hW.natDegree_map χ, S.w883369.1, w839286, Finset.card_univ]
  have w879939 : ∀ i, Fintype.card (E i) ≤ ∑ i, (𝒞.w646542 i).natDegree := fun i => by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => (𝒞.w646542 i).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
    rw [← (w917482 i).natDegree_map χ, S.w883369.2 i, w839286, Finset.card_univ]
  have w444354 : ∀ i b, ((w963393 𝒞 k₂ k₁ φ S).w891608 i b).natDegree ≤ ∑ i, (𝒞.w646542 i).natDegree := fun i b =>
    natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans
      ((w839286 _ _).trans_le ((Finset.card_le_univ _).trans (w879939 i)))
  have h0 : φ (algebraMap B (w777978 𝒞 k₂) 𝒞.vp * w889634 𝒞 k₂ (w202358 𝒞.W (𝒞.e ^ k₂))) =
      (w963393 𝒞 k₂ k₁ φ S).w733006 := by
    rw [map_mul, w774427 hφ]
    rfl
  have h1 := w570025 k₁ hφ w917482 S
  have h2 := fun i => w339710 k₁ hφ w917482 S i 1 (𝒞.e' i) ((w963393 𝒞 k₂ k₁ φ S).ep' i) fun σ => by
    rw [map_one, one_mul]
    rfl
  have h3 := fun i => w339710 k₁ hφ w917482 S i (w889634 𝒞 k₂ 𝒞.D) (𝒞.e' i * 𝒞.w476996 i)
    ((w963393 𝒞 k₂ k₁ φ S).ep' i * (w963393 𝒞 k₂ k₁ φ S).z i) fun σ => by
      rw [eval₂_mul, mul_left_comm]
      rfl
  have h4 := w833107 k₁ hφ hW S
  have h5 := w996275 k₁ hφ hW S
  have lt : ∀ k d : ℕ, min k (d + 1) < d + 2 := fun k d => by omega
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨j, k⟩ | μ, rfl⟩
    · exact .inl h0
    · exact .inr (.inl ⟨i, k, .inl (h1 i k)⟩)
    · exact .inr (.inl ⟨i, k, .inr (.inl (h2 i k))⟩)
    · exact .inr (.inl ⟨i, k, .inr (.inr (h3 i k))⟩)
    · exact .inr (.inr (.inl ⟨j, k, h4 j k⟩))
    · exact .inr (.inr (.inr ⟨fun j => μ j, fun j => (μ j).2.trans_eq w929975.symm, h5 _⟩))
  · rintro _ (rfl | ⟨i, k, rfl | rfl | rfl⟩ | ⟨j, k, rfl⟩ | ⟨μ, hμ, rfl⟩)
    · exact ⟨.inl (), h0⟩
    · exact ⟨.inr (.inl (i, ⟨_, lt k _⟩)),
        (h1 i _).trans (w871254 ((w839286 _ _).trans_le (w879939 i)) k).symm⟩
    · exact ⟨.inr (.inr (.inl (i, ⟨_, lt k _⟩))), (h2 i _).trans (w871254 (w444354 i _) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inl (i, ⟨_, lt k _⟩)))), (h3 i _).trans (w871254 (w444354 i _) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inl (j, ⟨_, lt k _⟩))))),
        (h4 j _).trans (w871254 ((w839286 _ _).trans_le w929975.le) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr fun j => ⟨μ j, (hμ j).trans_eq w929975⟩)))), h5 μ⟩

end Point

def w093173 : Fin 5 ⊕ Fin 3 × ζ → B :=
  Sum.elim ![𝒞.D, 𝒞.vp, 𝒞.β, (w570157 𝒞.W (derivative 𝒞.W)).coeff 0, w202358 𝒞.W (𝒞.e ^ k₂)] fun v =>
    (w570157 (𝒞.w646542 v.2) (![derivative (𝒞.w646542 v.2), w078115 𝒞 v.2, 𝒞.e' v.2] v.1)).coeff 0

omit [Fintype η] in
theorem w723397 : w665317 𝒞 k₂ = ∏ i, w093173 𝒞 k₂ i := by
  simp only [w665317, w093173, Fintype.prod_sum_type, Fintype.prod_prod_type, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

end w838412

open w925180

def w978841 (G : ℕ) : ℕ :=
  w759303 G + 1 + (w759303 G + 1) * G + (w759303 G + 1) + (G + G + w759303 G * G) + G * G + G + 1
def w976135 (G : ℕ) : ℕ := w759303 (w978841 G) * w759303 (w978841 G) + w759303 (w978841 G) + G
def w828597 (G : ℕ) : ℕ := (5 + 3 * G) * w976135 G
def w290142 (G : ℕ) : ℕ := 1 + (w759303 (w978841 G) + w759303 (w978841 G) * w978841 G + w759303 (w978841 G))
def w321709 (G : ℕ) : ℕ := G + (2 * (w290142 G + w290142 G * G + w290142 G) + G * G + 2 * G + 3)
def w801273 (G : ℕ) : ℕ := (3 + 4 * G) * (G * w321709 G) + w321709 G + G
def w615815 (G : ℕ) : ℕ :=
  w759303 (w801273 G) * w759303 (w801273 G) + w759303 (w801273 G) + (w976135 G + (1 + w976135 G) + w759303 G) + G + 1
def w642404 (G : ℕ) : ℕ :=
  w615815 G * (w828597 G + 1) + w828597 G + w615815 G + 3 * (G * (G * G + 2)) + (3 + 4 * G) * (G + 2) + (G + 1) ^ (3 + 4 * G) + 1

theorem w468395 {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (Φ : w925180 B) (𝒞 : w263970 B η ζ) {k₁ k₂ G : ℕ}
    (hW : 𝒞.W.Monic) (w917482 : ∀ i, (𝒞.w646542 i).Monic) (hG : k₁ + k₂ + Fintype.card η + Fintype.card ζ ≤ G)
    (w563522 : Φ.F G 𝒞.D) (w256573 : Φ.F G 𝒞.vp) (sβ : Φ.F G 𝒞.β) (w785121 : Φ.v185148.F G 𝒞.W) (w323712 : Φ.v185148.F G 𝒞.be)
    (w302158 : Φ.v185148.F G 𝒞.e) (w419095 : ∀ j, Φ.v185148.F G (𝒞.y j)) (w971800 : ∀ i, Φ.v185148.F G (𝒞.w456816 i)) (w970856 : ∀ i, Φ.v185148.F G (𝒞.w646542 i))
    (w236653 : ∀ i, Φ.v185148.F G (𝒞.w476996 i)) (w093797 : ∀ i, Φ.v185148.F G (𝒞.θ i)) (w433883 : ∀ i, Φ.v185148.F G (𝒞.e' i)) :
    ∃ hD : Φ.F (w828597 G) (w665317 𝒞 k₂), ∀ x, (Φ.v108557 hD).F (w615815 G) (w715416 𝒞 k₂ k₁ x) := by
  classical
  have up : ∀ {q a}, Φ.v185148.F a q → a ≤ w978841 G → Φ.v185148.F (w978841 G) q := Φ.v185148.mono
  have w234091 : G + 1 ≤ w978841 G := by unfold w978841; omega
  have sym : ∀ {m a}, m.Monic → Φ.v185148.F G m → Φ.v185148.F (w978841 G) a → Φ.F (w976135 G) (w202358 m a) ∧
      Φ.v185148.F (w759303 (w978841 G)) (w570157 m a) ∧ ∀ k, Φ.F (w976135 G) ((w570157 m a).coeff k) := fun hm h₁ h₂ =>
    have := w925443 Φ hm (up h₁ (by omega)) h₂
    ⟨Φ.mono this.1 (by unfold w976135; omega), this.2, fun k => Φ.mono (this.2.2 k) (by unfold w976135; omega)⟩
  have cp : ∀ i, Φ.v185148.F (w759303 G) (w400868 𝒞 i) := fun i => (w925443 Φ (w917482 i) (w970856 i) (w093797 i)).2
  have w423014 : ∀ i k, Φ.F (w976135 G) ((w400868 𝒞 i).coeff k) := fun i =>
    (sym (w917482 i) (w970856 i) (up (w093797 i) (by omega))).2.2
  have w627172 : ∀ i, Φ.v185148.F (w978841 G) (w078115 𝒞 i) := fun i =>
    up (Φ.w722190 (Φ.w165848 (cp i)) (w093797 i)) (by unfold w978841; omega)
  have w259781 : G ≤ w976135 G := Nat.le_add_left _ _
  have fac : ∀ i, Φ.F (w976135 G) (w093173 𝒞 k₂ i) := by
    rintro (i | ⟨j, i⟩)
    · fin_cases i
      exacts [Φ.mono w563522 w259781, Φ.mono w256573 w259781, Φ.mono sβ w259781, (sym hW w785121 (up (Φ.w165848 w785121) w234091)).2.2 0,
        (sym hW w785121 (up (Φ.v185148.pow w302158 (by omega : k₂ ≤ G)) (by unfold w978841; omega))).1]
    · fin_cases j
      exacts [(sym (w917482 i) (w970856 i) (up (Φ.w165848 (w970856 i)) w234091)).2.2 0, (sym (w917482 i) (w970856 i) (w627172 i)).2.2 0,
        (sym (w917482 i) (w970856 i) (up (w433883 i) (by omega))).2.2 0]
  have card : Fintype.card (Fin 5 ⊕ Fin 3 × ζ) ≤ 5 + 3 * G := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hD : Φ.F (w828597 G) (w665317 𝒞 k₂) := w723397 𝒞 k₂ ▸ Φ.v227210 _ _ card fun i _ => fac i
  refine ⟨hD, ?_⟩
  have inv : ∀ i, (Φ.v108557 hD).F 1 (w889634 𝒞 k₂ (w093173 𝒞 k₂ i)) := fun i =>
    Φ.w363193 hD ((w723397 𝒞 k₂).trans (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm)
      (Φ.v227210 _ _ ((Finset.card_le_univ _).trans card) fun j _ => fac j)
  have mp := fun {a q} => Φ.w554057 (a := a) (q := q) hD
  have w871141 := fun {a x} => Φ.w820935 (a := a) (x := x) hD
  generalize Φ.v108557 hD = Ψ at inv mp w871141 ⊢
  have w344810 : ∀ i {a}, Φ.v185148.F (w978841 G) a → Ψ.F 1 (w889634 𝒞 k₂ ((w570157 (𝒞.w646542 i) a).coeff 0)) →
      Ψ.v185148.F (w290142 G + w290142 G * G + w290142 G)
        ((w351662 𝒞 k₂ (𝒞.w646542 i) a).comp ((𝒞.w456816 i).map (algebraMap B (w777978 𝒞 k₂)))) := fun i _ ha hi =>
    Ψ.w722190 (Ψ.v185148.mul (Ψ.w660291 (Ψ.neg hi))
      (Ψ.w722190 (Ψ.w075293 (mp (sym (w917482 i) (w970856 i) ha).2.1)) (mp ha))) (mp (w971800 i))
  have w580876 : ∀ j, Ψ.v185148.F (w321709 G) (w382948 𝒞 k₂ k₁ j) := fun j => by
    refine Ψ.v185148.mul (mp w302158) ?_
    rcases j with j | l | ⟨j, i⟩
    · fin_cases j
      · exact Ψ.v185148.one' _
      · exact Ψ.v185148.mono (Ψ.w660291 (w871141 w256573)) (by omega)
      · exact Ψ.v185148.mono (Ψ.v185148.mul (Ψ.w660291 (Ψ.mul (Ψ.mul (inv (.inl 2)) (Ψ.pow (inv (.inl 1)) le_rfl)) (inv (.inl 0))))
          (mp w323712)) (by omega)
    · exact Ψ.v185148.mono (Ψ.v185148.mul (Ψ.w660291 (inv (.inl 0))) (mp (w419095 l))) (by omega)
    · fin_cases j
      · exact Ψ.v185148.mono (mp (Φ.w722190 (w093797 i) (w971800 i))) (by omega)
      · exact Ψ.v185148.mono (Ψ.v185148.mul (Ψ.w660291 (w871141 w256573)) (w344810 i (w627172 i) (inv (.inr (1, i))))) (by omega)
      · exact Ψ.v185148.mono (Ψ.v185148.mul (Ψ.w660291 (w871141 w256573)) (Ψ.v185148.mul (w344810 i (up (w433883 i) (by omega)) (inv (.inr (2, i))))
          (w344810 i (w627172 i) (inv (.inr (1, i)))))) (by omega)
  have w891608 : ∀ i {u a} k, Ψ.F 1 u → Φ.v185148.F (G + G) a → Ψ.F (w615815 G) (w089546 𝒞 k₂ i u a k) := fun i u a k hu ha => by
    refine Ψ.mono (Ψ.v812981 (a := w976135 G + (1 + w976135 G)) (c := w759303 G) _ _
      ((Finset.card_range _).trans_le (Nat.succ_le_succ (cp i).1)) fun j hj => ?_) (by unfold w615815; omega)
    have hj' : j - 1 - k ≤ w759303 G := by
      have := (cp i).1
      have := Finset.mem_range.1 hj
      omega
    split_ifs
    · exact Ψ.mul (w871141 (w423014 i j)) (Ψ.mul hu (w871141 (sym (w917482 i) (w970856 i)
        (up (Φ.v185148.mul ha (Φ.v185148.pow (w093797 i) hj')) (by unfold w978841; omega))).1))
    · exact Ψ.v665726 _
  have w487940 : Ψ.v185148.F (w801273 G) (𝒞.W.map (algebraMap B (w777978 𝒞 k₂))) := Ψ.v185148.mono (mp w785121) (Nat.le_add_left _ _)
  rintro (_ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨j, k⟩ | μ)
  · exact Ψ.mono (Ψ.mul (w871141 w256573) (inv (.inl 4))) (by unfold w615815; omega)
  · exact Ψ.mono (w871141 (w423014 i k)) (by unfold w615815; omega)
  · exact w891608 i k (Ψ.one' 1) (Φ.v185148.mono (w433883 i) (Nat.le_add_left _ _))
  · exact w891608 i k (inv (.inl 0)) (Φ.v185148.mul (w433883 i) (w236653 i))
  · exact Ψ.mono ((w925443 Ψ (hW.map _) w487940 (Ψ.v185148.mono (w580876 j) (by unfold w801273; omega))).2.2 k) (by unfold w615815; omega)
  · refine Ψ.mono (w925443 Ψ (hW.map _) w487940 (Ψ.v185148.mono (Ψ.v185148.v227210 (c := 3 + 4 * G) _ _ ?_ fun j _ =>
      Ψ.v185148.pow (w580876 j) ((μ j).2.le.trans w785121.1)) (by unfold w801273; omega))).1 (by unfold w615815; omega)
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega

theorem w731219 : w616844 w642404 := by
  classical
  rintro ι η ζ _ _ 𝒞 k₁ k₂ G hW w917482 hG ⟨⟨s1, s2, w624511⟩, ⟨w886459, w407511, w215507⟩, w550863, w228407⟩
  obtain ⟨hD, hb⟩ := w468395 (w049140 ι) 𝒞 hW w917482 hG s1 s2 w624511 (w214433 w886459) (w214433 w407511) (w214433 w215507)
    (fun j => w214433 (w550863 j)) (fun i => w214433 (w228407 i).1) (fun i => w214433 (w228407 i).2.1)
    (fun i => w214433 (w228407 i).2.2.1) (fun i => w214433 (w228407 i).2.2.2.1) fun i => w214433 (w228407 i).2.2.2.2
  choose b hs hb using hb
  let ε := (Fintype.equivFin (w573224 η ζ (∑ i, (𝒞.w646542 i).natDegree) 𝒞.W.natDegree)).symm
  refine ⟨w665317 𝒞 k₂, _, w615815 G, b ∘ ε, fun R _ _ χ => ⟨w784948 hW w917482 χ, fun A E _ _ _ S =>
    ⟨w594501 hW w917482 S, fun hu => ?_⟩⟩, ?_, by unfold w642404; omega,
    (w049140 ι).mono hD (by unfold w642404; omega), fun a => (w049140 ι).mono (hs _) (by unfold w642404; omega)⟩
  · have hφ := IsLocalization.Away.lift_comp (S := w777978 𝒞 k₂) (w665317 𝒞 k₂) hu
    refine ⟨_, (fun x => IsLocalization.Away.lift (w665317 𝒞 k₂) hu (w715416 𝒞 k₂ k₁ x)) ∘ ε, w604515 k₁ hφ S,
      w534852 k₁ hφ hW w917482 S, fun a => ?_, (ε.surjective.range_comp _).trans (w209383 k₁ hφ hW w917482 S)⟩
    rw [Function.comp_apply, Function.comp_apply, ← w774427 hφ (b (ε a)), ← hb, map_mul,
      w774427 hφ, map_pow]
  · have d1 : ∑ i, (𝒞.w646542 i).natDegree ≤ G * G :=
      (Finset.sum_le_card_nsmul _ _ G fun i _ => (w228407 i).2.1.1).trans (Nat.mul_le_mul_right G (by rw [Finset.card_univ]; omega))
    have c1 : Fintype.card (Fin 3 ⊕ η ⊕ Fin 3 × ζ) ≤ 3 + 4 * G := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      omega
    have h1 := Nat.mul_le_mul (by omega : Fintype.card ζ ≤ G) (Nat.add_le_add_right d1 2)
    have h2 := Nat.mul_le_mul c1 (Nat.add_le_add_right w886459.1 2)
    have h3 := (Nat.pow_le_pow_left (w886459.1.trans G.le_succ) _).trans (Nat.pow_le_pow_right G.succ_pos c1)
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_unit, w642404]
    rw [Nat.succ_eq_add_one] at h3
    omega

end w439130.w966260.Loc.w809669
