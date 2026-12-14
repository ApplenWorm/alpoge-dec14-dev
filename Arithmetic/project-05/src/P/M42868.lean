module
public import P.M10469

@[expose] public section

noncomputable section
namespace w439130.w966260.Loc.w024074
open Polynomial

section Lagrange
variable {R : Type*} [CommRing R]

def w739736 (n : ℕ) (G : R[X]) (c : R) : R[X] :=
  ∑ j ∈ Finset.range n, C (G.coeff j) * ∑ i ∈ Finset.range j, X ^ i * C c ^ (j - 1 - i)

theorem w023680 {n : ℕ} {G : R[X]} (hn : G.natDegree < n) (c : R) :
    (X - C c) * w739736 n G c = G - C (G.eval c) := by
  have h1 := G.as_sum_range' n hn
  have h2 := eval_eq_sum_range' hn c
  unfold w739736
  rw [Finset.mul_sum]
  calc ∑ j ∈ Finset.range n, (X - C c) * (C (G.coeff j) * ∑ i ∈ Finset.range j, X ^ i * C c ^ (j - 1 - i))
      = ∑ j ∈ Finset.range n, (monomial j (G.coeff j) - C (G.coeff j * c ^ j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have := geom_sum₂_mul (X : R[X]) (C c) j
        rw [← C_mul_X_pow_eq_monomial, C_mul, C_pow]
        linear_combination C (G.coeff j) * this
    _ = G - C (G.eval c) := by
        rw [Finset.sum_sub_distrib, ← h1, h2, map_sum]

theorem w172090 (n : ℕ) (G : R[X]) (c : R) (k : ℕ) :
    (w739736 n G c).coeff k = ∑ j ∈ Finset.range n, if k < j then G.coeff j * c ^ (j - 1 - k) else 0 := by
  unfold w739736
  rw [finset_sum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ i, (X ^ i * C c ^ (j - 1 - i) : R[X]).coeff k = if k = i then c ^ (j - 1 - i) else 0 := by
    intro i
    rw [← C_pow, mul_comm, coeff_C_mul_X_pow]
  rw [coeff_C_mul, finset_sum_coeff]
  simp only [h, Finset.sum_ite_eq, Finset.mem_range, mul_ite, mul_zero]

theorem w442689 [IsDomain R] {E : Type*} [Fintype E] [DecidableEq E] (c : E → R)
    (σ : E) {n : ℕ} (hn : (∏ τ, (X - C (c τ))).natDegree < n) :
    ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ)) = w739736 n (∏ τ, (X - C (c τ))) (c σ) := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (c σ))
  rw [Finset.mul_prod_erase _ (fun τ => X - C (c τ)) (Finset.mem_univ σ), w023680 hn, eval_prod,
    Finset.prod_eq_zero (f := fun τ => eval (c σ) (X - C (c τ))) (Finset.mem_univ σ) (by simp), C_0, sub_zero]

theorem w472122 [IsDomain R] {E : Type*} [Fintype E] [DecidableEq E] (c a : E → R) {n : ℕ}
    (hn : (∏ τ, (X - C (c τ))).natDegree < n) (k : ℕ) :
    (∑ σ, C (a σ) * ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ))).coeff k =
      ∑ j ∈ Finset.range n,
        if k < j then (∏ τ, (X - C (c τ))).coeff j * ∑ σ, a σ * c σ ^ (j - 1 - k) else 0 := by
  have hq : ∀ σ, ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ)) = w739736 n (∏ τ, (X - C (c τ))) (c σ) :=
    fun σ => w442689 c σ hn
  simp only [finset_sum_coeff, coeff_C_mul, hq, w172090, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte]
    exact Finset.sum_congr rfl fun σ _ => by ring
  · simp only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero]

theorem w675172 {E : Type*} [Fintype E] [DecidableEq E] (c : E → R) (σ : E) :
    (derivative (∏ τ, (X - C (c τ)))).eval (c σ) = ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) := by
  rw [← Finset.mul_prod_erase _ (fun τ => X - C (c τ)) (Finset.mem_univ σ), derivative_mul]
  simp [eval_prod]

theorem w647938 {S : Type*} [CommRing S] (φ : R →+* S) (g a : R[X]) {u : R}
    (hu : u * g.coeff 0 = 1) {x : S} (hx : g.eval₂ φ (a.eval₂ φ x) = 0) :
    (C (-u) * (divX g).comp a).eval₂ φ x * a.eval₂ φ x = 1 := by
  have h := congrArg (eval₂ φ (a.eval₂ φ x)) (divX_mul_X_add g)
  rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, hx] at h
  have hu' : φ u * φ (g.coeff 0) = 1 := by rw [← map_mul, hu, map_one]
  rw [eval₂_mul, eval₂_C, eval₂_comp, map_neg]
  linear_combination (-φ u) * h + hu'

theorem w871254 {P : R[X]} {d : ℕ} (h : P.natDegree ≤ d) (k : ℕ) :
    P.coeff k = P.coeff (min k (d + 1)) := by
  rcases le_or_gt k (d + 1) with hk | hk
  · rw [min_eq_left hk]
  · rw [min_eq_right hk.le, coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

end Lagrange

theorem w295810 {B S E : Type*} [CommRing B] [CommRing S] [Fintype E] [DecidableEq E]
    (χ : B →+* S) {G : B[X]} {c : E → S} (hG : G.map χ = ∏ τ, (X - C (c τ))) (σ : E) :
    (derivative G).eval₂ χ (c σ) = ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) := by
  rw [← eval_map, ← derivative_map, hG, w675172]

theorem w727706 {S E : Type*} [CommRing S] [IsDomain S] [Fintype E] [DecidableEq E] {c : E → S}
    (hc : Function.Injective c) (σ : E) : ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hτ => sub_ne_zero.2 (hc.ne (Finset.ne_of_mem_erase hτ).symm)

theorem w048464 {B S ι : Type*} [CommRing B] [CommRing S] [IsDomain S] [Fintype ι] (χ : B →+* S)
    {g : B[X]} {r : ι → S} (hg : g.map χ = ∏ i, (X - C (r i))) (hr : ∀ i, r i ≠ 0) : χ (g.coeff 0) ≠ 0 := by
  rw [← coeff_map, hg, coeff_zero_eq_eval_zero, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hr i

section w499788
variable (hS : w578878) {B : Type} [CommRing B]

open Classical in
def w202358 (m a : B[X]) : B := if hm : m.Monic then (hS B m a hm).choose else 0

open Classical in
def w570157 (m a : B[X]) : B[X] := if hm : m.Monic then (hS B m a hm).choose_spec.choose else 0

theorem w161435 {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] [IsDomain R] (χ : B →+* R)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) :
    χ (w202358 hS m a) = ∑ i, a.eval₂ χ (ρ i) ∧ (w570157 hS m a).map χ = ∏ i, (X - C (a.eval₂ χ (ρ i))) := by
  unfold w202358 w570157
  rw [dif_pos hm, dif_pos hm]
  exact (hS B m a hm).choose_spec.choose_spec.2.1 R χ ι ρ hρ hm'

theorem w217316 {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] (χ : B →+* R)
    (h : IsUnit (χ ((w570157 hS m a).coeff 0))) : IsCoprime (m.map χ) (a.map χ) := by
  unfold w570157 at h
  rw [dif_pos hm] at h
  exact (hS B m a hm).choose_spec.choose_spec.2.2 R χ h

end w499788

section w838412
variable (hS : w578878) {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : w263970 B η ζ)

def w400868 (i : ζ) : B[X] := w570157 hS (𝒞.w646542 i) (𝒞.θ i)

def w078115 (i : ζ) : B[X] := (derivative (w400868 hS 𝒞 i)).comp (𝒞.θ i)

variable (k₂ : ℕ)

def w665317 : B :=
  𝒞.D * 𝒞.vp * 𝒞.β * (w570157 hS 𝒞.W (derivative 𝒞.W)).coeff 0 *
    (∏ i, (w570157 hS (𝒞.w646542 i) (derivative (𝒞.w646542 i))).coeff 0) *
    (∏ i, (w570157 hS (𝒞.w646542 i) (w078115 hS 𝒞 i)).coeff 0) *
    (∏ i, (w570157 hS (𝒞.w646542 i) (𝒞.e' i)).coeff 0) * w202358 hS 𝒞.W (𝒞.e ^ k₂)

theorem w304564 :
    𝒞.D ∣ w665317 hS 𝒞 k₂ ∧ 𝒞.vp ∣ w665317 hS 𝒞 k₂ ∧ 𝒞.β ∣ w665317 hS 𝒞 k₂ ∧
      (w570157 hS 𝒞.W (derivative 𝒞.W)).coeff 0 ∣ w665317 hS 𝒞 k₂ ∧
      (∀ i, (w570157 hS (𝒞.w646542 i) (derivative (𝒞.w646542 i))).coeff 0 ∣ w665317 hS 𝒞 k₂) ∧
      (∀ i, (w570157 hS (𝒞.w646542 i) (w078115 hS 𝒞 i)).coeff 0 ∣ w665317 hS 𝒞 k₂) ∧
      (∀ i, (w570157 hS (𝒞.w646542 i) (𝒞.e' i)).coeff 0 ∣ w665317 hS 𝒞 k₂) ∧
      w202358 hS 𝒞.W (𝒞.e ^ k₂) ∣ w665317 hS 𝒞 k₂ := by
  unfold w665317
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, dvd_mul_left _ _⟩
  · exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _).mul_right _
  · exact (((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _
  · exact ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _

variable {hS 𝒞 k₂} in
theorem w784948 (hW : 𝒞.W.Monic) (w917482 : ∀ i, (𝒞.w646542 i).Monic) {R : Type} [CommRing R] (χ : B →+* R)
    (hu : IsUnit (χ (w665317 hS 𝒞 k₂))) :
    IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.w646542 i).map χ).Separable := by
  obtain ⟨h1, h2, -, h4, h5, -, -, -⟩ := w304564 hS 𝒞 k₂
  have hd : ∀ x, x ∣ w665317 hS 𝒞 k₂ → IsUnit (χ x) := fun x hx => isUnit_of_dvd_unit (map_dvd χ hx) hu
  refine ⟨hd _ h1, hd _ h2, ?_, fun i => ?_⟩
  · rw [separable_def, derivative_map]
    exact w217316 hS hW _ χ (hd _ h4)
  · rw [separable_def, derivative_map]
    exact w217316 hS (w917482 i) _ χ (hd _ (h5 i))

variable {hS 𝒞 k₂} in
theorem w594501 (hW : 𝒞.W.Monic) (w917482 : ∀ i, (𝒞.w646542 i).Monic) {R : Type} [CommRing R] [IsDomain R]
    {χ : B →+* R} {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (S : 𝒞.w565168 χ A E) (hg : S.v893965 k₂) : χ (w665317 hS 𝒞 k₂) ≠ 0 := by
  classical
  obtain ⟨w988487, w991681, w720465, w216018, ge, w775441⟩ := hg
  have h4 : χ ((w570157 hS 𝒞.W (derivative 𝒞.W)).coeff 0) ≠ 0 :=
    w048464 χ (w161435 hS hW _ χ S.inj.1 S.w883369.1).2 fun a => by
      rw [w295810 χ S.w883369.1 a]
      exact w727706 S.inj.1 a
  have h5 : ∀ i, χ ((w570157 hS (𝒞.w646542 i) (derivative (𝒞.w646542 i))).coeff 0) ≠ 0 := fun i =>
    w048464 χ (w161435 hS (w917482 i) _ χ (S.inj.2 i) (S.w883369.2 i)).2 fun σ => by
      rw [w295810 χ (S.w883369.2 i) σ]
      exact w727706 (S.inj.2 i) σ
  have w911673 : ∀ i, χ ((w570157 hS (𝒞.w646542 i) (w078115 hS 𝒞 i)).coeff 0) ≠ 0 := fun i =>
    w048464 χ (w161435 hS (w917482 i) _ χ (S.inj.2 i) (S.w883369.2 i)).2 fun σ => by
      have hd := w295810 χ (w161435 hS (w917482 i) (𝒞.θ i) χ (S.inj.2 i) (S.w883369.2 i)).2 σ
      rw [w078115, eval₂_comp]
      exact hd ▸ w727706 (w216018 i) σ
  have h7 : ∀ i, χ ((w570157 hS (𝒞.w646542 i) (𝒞.e' i)).coeff 0) ≠ 0 := fun i =>
    w048464 χ (w161435 hS (w917482 i) _ χ (S.inj.2 i) (S.w883369.2 i)).2 (ge i)
  have w376869 : χ (w202358 hS 𝒞.W (𝒞.e ^ k₂)) ≠ 0 := by
    rw [(w161435 hS hW _ χ S.inj.1 S.w883369.1).1]
    simpa only [eval₂_pow] using w775441
  simp only [w665317, map_mul, map_prod]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero w988487 w991681) w720465) h4)
    (Finset.prod_ne_zero_iff.2 fun i _ => h5 i)) (Finset.prod_ne_zero_iff.2 fun i _ => w911673 i))
    (Finset.prod_ne_zero_iff.2 fun i _ => h7 i)) w376869

abbrev w777978 : Type := Localization.Away (w665317 hS 𝒞 k₂)

def w889634 (x : B) : w777978 hS 𝒞 k₂ := Ring.inverse (algebraMap B (w777978 hS 𝒞 k₂) x)

def w351662 (m a : B[X]) : (w777978 hS 𝒞 k₂)[X] :=
  C (-w889634 hS 𝒞 k₂ ((w570157 hS m a).coeff 0)) *
    (divX ((w570157 hS m a).map (algebraMap B (w777978 hS 𝒞 k₂)))).comp (a.map (algebraMap B (w777978 hS 𝒞 k₂)))

variable (k₁ : ℕ)

def w382948 (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) : (w777978 hS 𝒞 k₂)[X] :=
  𝒞.e.map (algebraMap B (w777978 hS 𝒞 k₂)) *
    j.elim
      ![1, C (algebraMap B (w777978 hS 𝒞 k₂) 𝒞.vp),
        C (w889634 hS 𝒞 k₂ 𝒞.β * w889634 hS 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * w889634 hS 𝒞 k₂ 𝒞.D) *
          𝒞.be.map (algebraMap B (w777978 hS 𝒞 k₂))]
      (Sum.elim (fun l => C (w889634 hS 𝒞 k₂ 𝒞.D) * (𝒞.y l).map (algebraMap B (w777978 hS 𝒞 k₂))) fun v =>
        ![((𝒞.θ v.2).comp (𝒞.w456816 v.2)).map (algebraMap B (w777978 hS 𝒞 k₂)),
          C (algebraMap B (w777978 hS 𝒞 k₂) 𝒞.vp) *
            (w351662 hS 𝒞 k₂ (𝒞.w646542 v.2) (w078115 hS 𝒞 v.2)).comp
              ((𝒞.w456816 v.2).map (algebraMap B (w777978 hS 𝒞 k₂))),
          C (algebraMap B (w777978 hS 𝒞 k₂) 𝒞.vp) *
            ((w351662 hS 𝒞 k₂ (𝒞.w646542 v.2) (𝒞.e' v.2)).comp ((𝒞.w456816 v.2).map (algebraMap B (w777978 hS 𝒞 k₂))) *
              (w351662 hS 𝒞 k₂ (𝒞.w646542 v.2) (w078115 hS 𝒞 v.2)).comp
                ((𝒞.w456816 v.2).map (algebraMap B (w777978 hS 𝒞 k₂))))] v.1)

def w963393 {R : Type} [CommRing R] {χ : B →+* R} (φ : w777978 hS 𝒞 k₂ →+* R) {A : Type} {E : ζ → Type}
    [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.w565168 χ A E) : w189047 R η ζ A E where
  s := S.s
  w456816 i σ := (𝒞.θ i).eval₂ χ (S.ρ i σ)
  ep' i σ := (𝒞.e' i).eval₂ χ (S.ρ i σ)
  z i σ := φ (w889634 hS 𝒞 k₂ 𝒞.D) * (𝒞.w476996 i).eval₂ χ (S.ρ i σ)
  f670928 a := 𝒞.e.eval₂ χ (S.Θ a)
  be a := φ (w889634 hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  w705934 a := φ (w889634 hS 𝒞 k₂ 𝒞.β * w889634 hS 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * w889634 hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  y j a := φ (w889634 hS 𝒞 k₂ 𝒞.D) * (𝒞.y j).eval₂ χ (S.Θ a)
  ia i a := χ 𝒞.vp * (w351662 hS 𝒞 k₂ (𝒞.w646542 i) (w078115 hS 𝒞 i)).eval₂ φ (S.ρ i (S.s i a))
  ib i a := χ 𝒞.vp * ((w351662 hS 𝒞 k₂ (𝒞.w646542 i) (𝒞.e' i)).eval₂ φ (S.ρ i (S.s i a)) *
    (w351662 hS 𝒞 k₂ (𝒞.w646542 i) (w078115 hS 𝒞 i)).eval₂ φ (S.ρ i (S.s i a)))
  vp := χ 𝒞.vp
  β := χ 𝒞.β
  w733006 := χ 𝒞.vp * φ (w889634 hS 𝒞 k₂ (w202358 hS 𝒞.W (𝒞.e ^ k₂)))

abbrev w573224 (η ζ : Type) (d e : ℕ) : Type :=
  Unit ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) × Fin (e + 2)) ⊕
    ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) → Fin e)

def w089546 (i : ζ) (u : w777978 hS 𝒞 k₂) (a : B[X]) (k : ℕ) : w777978 hS 𝒞 k₂ :=
  ∑ j ∈ Finset.range ((w400868 hS 𝒞 i).natDegree + 1),
    if k < j then algebraMap B (w777978 hS 𝒞 k₂) ((w400868 hS 𝒞 i).coeff j) *
      (u * algebraMap B (w777978 hS 𝒞 k₂) (w202358 hS (𝒞.w646542 i) (a * 𝒞.θ i ^ (j - 1 - k)))) else 0

def w715416 : w573224 η ζ (∑ i, (𝒞.w646542 i).natDegree) 𝒞.W.natDegree → w777978 hS 𝒞 k₂ :=
  Sum.elim (fun _ => algebraMap B (w777978 hS 𝒞 k₂) 𝒞.vp * w889634 hS 𝒞 k₂ (w202358 hS 𝒞.W (𝒞.e ^ k₂))) <|
  Sum.elim (fun x => algebraMap B (w777978 hS 𝒞 k₂) ((w400868 hS 𝒞 x.1).coeff x.2)) <|
  Sum.elim (fun x => w089546 hS 𝒞 k₂ x.1 1 (𝒞.e' x.1) x.2) <|
  Sum.elim (fun x => w089546 hS 𝒞 k₂ x.1 (w889634 hS 𝒞 k₂ 𝒞.D) (𝒞.e' x.1 * 𝒞.w476996 x.1) x.2) <|
  Sum.elim (fun x => (w570157 hS (𝒞.W.map (algebraMap B (w777978 hS 𝒞 k₂))) (w382948 hS 𝒞 k₂ k₁ x.1)).coeff x.2)
    fun μ => w202358 hS (𝒞.W.map (algebraMap B (w777978 hS 𝒞 k₂))) (∏ j, w382948 hS 𝒞 k₂ k₁ j ^ (μ j : ℕ))

section Point
variable {hS 𝒞 k₂} {R : Type} [CommRing R] [IsDomain R] {χ : B →+* R} {φ : w777978 hS 𝒞 k₂ →+* R}
  (hφ : φ.comp (algebraMap B (w777978 hS 𝒞 k₂)) = χ)
include hφ

theorem w774427 (x : B) : φ (algebraMap B (w777978 hS 𝒞 k₂) x) = χ x := by
  rw [← hφ, RingHom.comp_apply]

theorem w560092 {x : B} (hx : x ∣ w665317 hS 𝒞 k₂) : φ (w889634 hS 𝒞 k₂ x) * χ x = 1 := by
  have hu : IsUnit (algebraMap B (w777978 hS 𝒞 k₂) x) :=
    isUnit_of_dvd_unit (map_dvd _ hx) (IsLocalization.Away.algebraMap_isUnit _)
  rw [← w774427 hφ, ← map_mul, w889634, Ring.inverse_mul_cancel _ hu, map_one]

theorem w958040 {m : B[X]} (hm : m.Monic) (a : B[X]) (hd : (w570157 hS m a).coeff 0 ∣ w665317 hS 𝒞 k₂)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) (σ : ι) :
    (w351662 hS 𝒞 k₂ m a).eval₂ φ (ρ σ) * a.eval₂ χ (ρ σ) = 1 := by
  have hx : IsUnit (algebraMap B (w777978 hS 𝒞 k₂) ((w570157 hS m a).coeff 0)) :=
    isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.Away.algebraMap_isUnit _)
  have hz : eval₂ χ (a.eval₂ χ (ρ σ)) (w570157 hS m a) = 0 := by
    rw [← eval_map, (w161435 hS hm a χ hρ hm').2, eval_prod]
    exact Finset.prod_eq_zero (f := fun τ => eval (a.eval₂ χ (ρ σ)) (X - C (a.eval₂ χ (ρ τ))))
      (Finset.mem_univ σ) (by simp)
  have key := w647938 φ ((w570157 hS m a).map (algebraMap B (w777978 hS 𝒞 k₂)))
    (a.map (algebraMap B (w777978 hS 𝒞 k₂))) (u := w889634 hS 𝒞 k₂ ((w570157 hS m a).coeff 0))
    (by rw [coeff_map, w889634, Ring.inverse_mul_cancel _ hx]) (x := ρ σ)
    (by rw [eval₂_map, eval₂_map, hφ, hz])
  rw [eval₂_map, hφ] at key
  exact key


theorem w604515 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.w565168 χ A E) :
    S.w077896 (w963393 hS 𝒞 k₂ k₁ φ S) := by
  have hD := w560092 hφ (w304564 hS 𝒞 k₂).1
  refine ⟨rfl, rfl, rfl, fun i σ => ⟨rfl, rfl, ?_⟩, fun a => ⟨rfl, ?_, fun j => ?_⟩⟩ <;>
    simp only [w963393] <;> rw [← mul_assoc, mul_comm (χ 𝒞.D), hD, one_mul]

theorem w789739 (w917482 : ∀ i, (𝒞.w646542 i).Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (S : 𝒞.w565168 χ A E) (i : ζ) (σ : E i) :
    (w963393 hS 𝒞 k₂ k₁ φ S).g' i σ = (w078115 hS 𝒞 i).eval₂ χ (S.ρ i σ) := by
  have hd := w295810 χ (w161435 hS (w917482 i) (𝒞.θ i) χ (S.inj.2 i) (S.w883369.2 i)).2 σ
  rw [w078115, eval₂_comp]
  exact hd.symm

theorem w534852 (hW : 𝒞.W.Monic) (w917482 : ∀ i, (𝒞.w646542 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.w565168 χ A E) : (w963393 hS 𝒞 k₂ k₁ φ S).v364617 k₁ k₂ := by
  obtain ⟨hD, w573381, hβ, -, -, hθ, he, w592256⟩ := w304564 hS 𝒞 k₂
  have hD' := w560092 hφ hD
  have hv' := w560092 hφ w573381
  have hβ' := w560092 hφ hβ
  have w046262 := w560092 hφ w592256
  have w182117 : (φ (w889634 hS 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1) = 1 := by rw [hv', one_pow]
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
    linear_combination (φ (w889634 hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a) *
      (φ (w889634 hS 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1)) * hβ' + (φ (w889634 hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)) * w182117
  · have hs : ∑ a, (w963393 hS 𝒞 k₂ k₁ φ S).f670928 a ^ k₂ = χ (w202358 hS 𝒞.W (𝒞.e ^ k₂)) := by
      rw [(w161435 hS hW _ χ S.inj.1 S.w883369.1).1]
      simp only [w963393, eval₂_pow]
    rw [hs]
    exact w456038 w046262

theorem w048650 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.w565168 χ A E)
    (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (a : A) :
    (w963393 hS 𝒞 k₂ k₁ φ S).w580876 j a = (w382948 hS 𝒞 k₂ k₁ j).eval₂ φ (S.Θ a) := by
  have h' := w774427 hφ
  rcases j with f | l | ⟨f, i⟩
  · fin_cases f <;>
      simp [w189047.w580876, w382948, w963393, eval₂_map, eval₂_mul, eval₂_pow, eval₂_C, hφ, h', -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] <;> ring
  · simp [w189047.w580876, w382948, w963393, eval₂_map, hφ, h']
  · fin_cases f <;> simp [w189047.w580876, w382948, w963393, eval₂_map, eval₂_comp, hφ, h', S.w456816]

theorem w570025 (w917482 : ∀ i, (𝒞.w646542 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] (S : 𝒞.w565168 χ A E) (i : ζ) (k : ℕ) :
    φ (algebraMap B (w777978 hS 𝒞 k₂) ((w400868 hS 𝒞 i).coeff k)) =
      (∏ σ, (X - C ((w963393 hS 𝒞 k₂ k₁ φ S).w456816 i σ))).coeff k := by
  rw [w774427 hφ, ← coeff_map]
  exact congrArg (coeff · k) (w161435 hS (w917482 i) (𝒞.θ i) χ (S.inj.2 i) (S.w883369.2 i)).2

theorem w339710 (w917482 : ∀ i, (𝒞.w646542 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.w565168 χ A E) (i : ζ) (u : w777978 hS 𝒞 k₂) (a : B[X])
    (b : E i → R) (hb : ∀ σ, b σ = φ u * a.eval₂ χ (S.ρ i σ)) (k : ℕ) :
    φ (w089546 hS 𝒞 k₂ i u a k) = ((w963393 hS 𝒞 k₂ k₁ φ S).w891608 i b).coeff k := by
  have h' := w774427 hφ
  have hG : (w400868 hS 𝒞 i).map χ = ∏ τ, (X - C ((w963393 hS 𝒞 k₂ k₁ φ S).w456816 i τ)) :=
    (w161435 hS (w917482 i) (𝒞.θ i) χ (S.inj.2 i) (S.w883369.2 i)).2
  have hn : (∏ τ, (X - C ((w963393 hS 𝒞 k₂ k₁ φ S).w456816 i τ))).natDegree <
      (w400868 hS 𝒞 i).natDegree + 1 := by
    rw [← hG]
    exact Nat.lt_succ_of_le natDegree_map_le
  rw [w189047.w891608, w472122 _ _ hn, w089546, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte, map_mul, h', ← hG, coeff_map, Finset.mul_sum, hb,
      (w161435 hS (w917482 i) (a * 𝒞.θ i ^ (j - 1 - k)) χ (S.inj.2 i) (S.w883369.2 i)).1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [w963393, eval₂_mul, eval₂_pow]
    ring
  · simp only [h, ↓reduceIte, map_zero]

theorem w626299 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.w565168 χ A E) :
    (𝒞.W.map (algebraMap B (w777978 hS 𝒞 k₂))).map φ = ∏ a, (X - C (S.Θ a)) := by
  rw [map_map, hφ, S.w883369.1]

theorem w833107 (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.w565168 χ A E) (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (k : ℕ) :
    φ ((w570157 hS (𝒞.W.map (algebraMap B (w777978 hS 𝒞 k₂))) (w382948 hS 𝒞 k₂ k₁ j)).coeff k) =
      (∏ a, (X - C ((w963393 hS 𝒞 k₂ k₁ φ S).w580876 j a))).coeff k := by
  rw [← coeff_map, (w161435 hS (hW.map _) (w382948 hS 𝒞 k₂ k₁ j) φ S.inj.1 (w626299 hφ S)).2]
  simp only [w048650 k₁ hφ S]

theorem w996275 (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.w565168 χ A E) (μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ) :
    φ (w202358 hS (𝒞.W.map (algebraMap B (w777978 hS 𝒞 k₂))) (∏ j, w382948 hS 𝒞 k₂ k₁ j ^ μ j)) =
      ∑ a, ∏ j, (w963393 hS 𝒞 k₂ k₁ φ S).w580876 j a ^ μ j := by
  rw [(w161435 hS (hW.map _) _ φ S.inj.1 (w626299 hφ S)).1]
  simp only [eval₂_finset_prod, eval₂_pow, w048650 k₁ hφ S]

omit hφ in
theorem w839286 {ι : Type} (t : Finset ι) (c : ι → R) : (∏ i ∈ t, (X - C (c i))).natDegree = t.card := by
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

theorem w209383 (hW : 𝒞.W.Monic) (w917482 : ∀ i, (𝒞.w646542 i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.w565168 χ A E) :
    Set.range (fun x => φ (w715416 hS 𝒞 k₂ k₁ x)) = (w963393 hS 𝒞 k₂ k₁ φ S).w382262 := by
  have w929975 : Fintype.card A = 𝒞.W.natDegree := by
    rw [← hW.natDegree_map χ, S.w883369.1, w839286, Finset.card_univ]
  have w879939 : ∀ i, Fintype.card (E i) ≤ ∑ i, (𝒞.w646542 i).natDegree := fun i => by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => (𝒞.w646542 i).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
    rw [← (w917482 i).natDegree_map χ, S.w883369.2 i, w839286, Finset.card_univ]
  have w444354 : ∀ i b, ((w963393 hS 𝒞 k₂ k₁ φ S).w891608 i b).natDegree ≤ ∑ i, (𝒞.w646542 i).natDegree := fun i b =>
    natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans
      ((w839286 _ _).trans_le ((Finset.card_le_univ _).trans (w879939 i)))
  have h0 : φ (algebraMap B (w777978 hS 𝒞 k₂) 𝒞.vp * w889634 hS 𝒞 k₂ (w202358 hS 𝒞.W (𝒞.e ^ k₂))) =
      (w963393 hS 𝒞 k₂ k₁ φ S).w733006 := by
    rw [map_mul, w774427 hφ]
    rfl
  have h1 := w570025 k₁ hφ w917482 S
  have h2 := fun i => w339710 k₁ hφ w917482 S i 1 (𝒞.e' i) ((w963393 hS 𝒞 k₂ k₁ φ S).ep' i) fun σ => by
    rw [map_one, one_mul]
    rfl
  have h3 := fun i => w339710 k₁ hφ w917482 S i (w889634 hS 𝒞 k₂ 𝒞.D) (𝒞.e' i * 𝒞.w476996 i)
    ((w963393 hS 𝒞 k₂ k₁ φ S).ep' i * (w963393 hS 𝒞 k₂ k₁ φ S).z i) fun σ => by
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
end w838412
end w439130.w966260.Loc.w024074

namespace w439130.w966260.Loc
open w024074

theorem w563519 : w219327 := by
  classical
  intro hS B η ζ _ _ _ 𝒞 k₁ k₂ hW w917482
  obtain ⟨⟨_, N, rfl⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (w665317 hS 𝒞 k₂))
    (w715416 hS 𝒞 k₂ k₁)
  choose b hb using hb
  let ε := (Fintype.equivFin (w573224 η ζ (∑ i, (𝒞.w646542 i).natDegree) 𝒞.W.natDegree)).symm
  refine ⟨w665317 hS 𝒞 k₂, _, N, b ∘ ε, fun R _ _ χ => ⟨w784948 hW w917482 χ, fun A E _ _ _ S =>
    ⟨w594501 hW w917482 S, fun hu => ?_⟩⟩⟩
  have hφ := IsLocalization.Away.lift_comp (S := w777978 hS 𝒞 k₂) (w665317 hS 𝒞 k₂) hu
  refine ⟨_, (fun x => IsLocalization.Away.lift (w665317 hS 𝒞 k₂) hu (w715416 hS 𝒞 k₂ k₁ x)) ∘ ε, w604515 k₁ hφ S,
    w534852 k₁ hφ hW w917482 S, fun a => ?_, (ε.surjective.range_comp _).trans (w209383 k₁ hφ hW w917482 S)⟩
  rw [Function.comp_apply, Function.comp_apply, ← w774427 hφ (b (ε a)), hb, Algebra.smul_def, map_mul,
    w774427 hφ, map_pow]

end w439130.w966260.Loc
