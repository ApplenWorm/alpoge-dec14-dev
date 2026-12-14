module
public import P.M09459
public import P.M23190
public import P.M66545
public import P.M11140

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial NumberField w351061 w439130.V.w618655
open w439130.V.w214750.v126221 (subst w030355)
open Fintype (card)
open w720699 w548160
open w439130.V.w214750.v126221 (w163626.w552000)

namespace w303081

theorem w430096 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : (b + 2) ^ 2 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold w522146
  calc (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))

theorem w656114 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (g : ℕ) :
    G (G (G (G g))) * (1 + G g * G g) ≤ G' g ∧ G (G (G g)) ≤ G' g ∧ G g ≤ G' g := by
  have hsq := w430096 h.1
  have hle : ∀ b, b ≤ G b := fun b => le_trans (by nlinarith) (hsq b)
  have hmono := h.1.1
  have w004267 := h.2 g
  have w674330 : G g ≤ G (G g) := hle _
  have w399631 : G (G g) ≤ G (G (G g)) := hle _
  have w532452 : G (G (G g)) ≤ G (G (G (G g))) := hle _
  have w514551 : G (G (G (G g))) * (1 + G g * G g) ≤ G (G (G (G (G g)))) := by
    refine le_trans ?_ (hsq _)
    have : 1 + G g * G g ≤ G (G (G (G g))) + 2 := by nlinarith [hsq (G g)]
    nlinarith
  have chain : ∀ n, G (G (G (G (G g)))) ≤ G^[n + 5] g := by
    intro n
    induction n with
    | zero => simp [Function.iterate_succ_apply']
    | succ n ih =>
      rw [show n + 1 + 5 = (n + 5) + 1 by omega, Function.iterate_succ_apply']
      exact ih.trans (hle _)
  have h4 := chain 4
  refine ⟨le_trans w514551 (h4.trans w004267), le_trans (w532452.trans (le_trans ?_ w514551)) (h4.trans w004267),
    le_trans w674330 (le_trans w399631 (le_trans ?_ w514551) |>.trans (h4.trans w004267))⟩
  · nlinarith
  · nlinarith

theorem w069882 {γ : Type} {n n' : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (h : w596923 n P) (hn : n ≤ n') :
    w596923 n' P :=
  ⟨h.1.trans hn, fun k => w450958.w586498 hn (h.2 k)⟩

theorem w008342 {γ : Type} {n : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (h : w596923 n P) :
    w596923 (2 * n) (Polynomial.derivative P) := by
  refine ⟨(Polynomial.natDegree_derivative_le P).trans (by have := h.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ n
  · have hC : v992012 n (MvPolynomial.C ((k : ℤ) + 1) : MvPolynomial γ ℤ) :=
      w450958.w191211 (by
        have : k + 1 < 2 ^ n := Nat.lt_two_pow_self.trans_le' hk |>.trans_le le_rfl
        omega)
    have := w450958.w248387 (h.2 (k + 1)) hC
    rw [two_mul]
    convert this using 1
    simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h.1; omega), zero_mul]
    exact w450958.w231464 _

theorem v341076 {γ ι K : Type} [Field K] [CharZero K] (c : γ → K) (T : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (w295639 : W.Monic) (w547309 : w930919 c T ϑ W = 0)
    (w159613 : w439130.V.w972680.v896987 c T ϑ W) : w930919 c T ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : 1 ≤ W.natDegree := by
    by_contra h0
    have w537358 : W = 1 := w295639.natDegree_eq_zero.1 (by omega)
    subst w537358
    simp [w930919] at w547309
  have := w159613 _ (Polynomial.degree_derivative_lt w295639.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, w295639.coeff_natDegree, one_mul] at this
  simp only [w021680, map_add, map_natCast, map_one] at this
  norm_cast at this

theorem w251357 {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {Q : MvPolynomial σ ℤ}
    (h : v992012 g (rename f Q)) : v992012 g Q :=
  w450958.w044159 (Finsupp.mapDomain f) (Finsupp.mapDomain_injective hf)
    (fun b => (coeff_rename_mapDomain f hf Q b).symm) (fun b => by rw [Finsupp.degree_mapDomain]) h

theorem w494387 {γ ι S : Type} {s : ℕ} [CommRing S] (c : γ → S) (t : Fin s → S) (θ : S)
    (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (f : MvPolynomial ι ℤ) (hB : IsUnit (w930919 c t θ B)) :
    w930919 c t θ (w149695 B A f) = w930919 c t θ B ^ f.totalDegree *
      aeval (fun l => w930919 c t θ (A l) * Ring.inverse (w930919 c t θ B)) f := by
  set b := w930919 c t θ B
  have hbv : b * Ring.inverse b = 1 := Ring.mul_inverse_cancel _ hB
  simp only [w149695, w930919, Polynomial.eval₂_finsetSum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : α.degree ≤ f.totalDegree := le_totalDegree hα
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_finsetProd,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [w021680, coe_eval₂Hom, eval₂_C]
  simp only [algebraMap_int_eq, eq_intCast]
  have w795580 : ∑ i ∈ α.support, α i = α.degree := rfl
  rw [w795580]
  have key : b ^ f.totalDegree * Ring.inverse b ^ α.degree = b ^ (f.totalDegree - α.degree) := by
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, ← mul_pow, hbv, one_pow, mul_one]
  change _ * b ^ (f.totalDegree - α.degree) = _
  rw [← key]
  ring

theorem w338557 (w513829 : w281190) (hS : w104271) (hP : w007300) : w964330 := by
  intro w333706 a G G' w424931 w465117 w203611 w319278 hInv σ _ _ r 𝓛 g x V A ρ ha hρ hsize w552858 t
  let z₀ : w439130.V.v294081 ℚ ℚ := ⟨⊤, (⊤ : Subring ℚ).subtype⟩
  have w107972 : z₀.val ∘ 𝓛.c = 𝓛.c := funext fun k => by simp [w439130.V.v294081.val, z₀]
  have het := w513829 σ r 𝓛 x V A w552858
  obtain ⟨K', _, _, x', z', -, hF, hx', w579418, hind, -⟩ := w333706 ℚ ℚ 𝓛.γ (σ ⊕ Fin r) z₀ 𝓛.c
    (Finset.univ.map (v456095 𝓛)) (w215121 𝓛) x (fun k => trivial) (by simp [z₀]) (by rw [w107972]; exact het)
  set T := Finset.univ.map (v456095 𝓛) with hT
  have hφ : ∀ {y : K'} (h : y ∈ z'.A), z'.φ ⟨y, h⟩ = z'.val y := fun h => by
    simp [w439130.V.v294081.val, h]
  let xA : σ ⊕ Fin r → z'.A := fun l => ⟨x' l, (hx' l).1⟩
  have hxA : ∀ l, z'.φ (xA l) = x l := fun l => by rw [hφ]; exact (hx' l).2
  have hq : ∀ q : ℚ, algebraMap ℚ K' q ∈ z'.A ∧ z'.val (algebraMap ℚ K' q) = q := fun q => by
    have := hF q trivial; simpa [w439130.V.v294081.val, z₀] using this
  let w255117 : ℚ → z'.A := fun q => ⟨algebraMap ℚ K' q, (hq q).1⟩
  have w004919 : ∀ q, z'.φ (w255117 q) = q := fun q => by rw [hφ]; exact (hq q).2
  have w142519 : w991101 T (fun i => subst 𝓛.c (w215121 𝓛 i)) x' := by
    refine w693248 z'.A z'.φ 𝓛.c (w255117 ∘ 𝓛.c) (fun k => rfl) (fun k => w004919 _) T (w215121 𝓛) xA x hxA
      (fun i hi => ?_) het
    rw [← w811663]
    exact w579418 i hi
  have w603313 : AlgebraicIndependent ℚ (x' ∘ v456095 𝓛) :=
    hind.comp (fun j => ⟨v456095 𝓛 j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩)
      (fun i j h => (v456095 𝓛).injective (congrArg Subtype.val h))
  have w317217 : ∀ i, v992012 g (w215121 𝓛 i) := by
    rintro (i | i)
    · exact w450958.w903527 (hsize.2.1 i) _
    · exact hsize.2.2 i
  obtain ⟨γ', _, c', j, θ, W, B, A', w915272, hθ, w703229, w287275, w914168, w295639, hgen⟩ := w319278 g 𝓛.s ℚ K' 𝓛.γ (σ ⊕ Fin r) 𝓛.c
    (v456095 𝓛) (w215121 𝓛) x' (by simpa [Fintype.card_sum] using ha) hsize.1 w317217 w142519 w603313
  obtain ⟨w547309, w159613, hB0, hAx⟩ := hgen
  set w769879 := w021680 (algebraMap ℚ K' ∘ c') x' θ with w208193
  set ϑ : ℚ := w021680 c' x θ with w370961
  let w929975 : γ' → z'.A := fun k => w255117 (c' k)
  let w780317 : z'.A := w021680 w929975 xA θ
  have hsub : ∀ P, ((w930919 w929975 (xA ∘ v456095 𝓛) w780317 P : z'.A) : K') =
      w930919 (algebraMap ℚ K' ∘ c') (x' ∘ v456095 𝓛) w769879 P := fun P => by
    have h1 := w417466 z'.A.subtype w929975 (xA ∘ v456095 𝓛) w780317 P
    have h2 := w377777 z'.A.subtype w929975 xA θ
    simp only [Subring.coe_subtype] at h1 h2
    rw [h1, h2]; rfl
  have w970366 : z'.φ ∘ w929975 = c' := funext fun k => w004919 _
  have hxφ : z'.φ ∘ xA = x := funext hxA
  have hspec : ∀ P, z'.φ (w930919 w929975 (xA ∘ v456095 𝓛) w780317 P) = w930919 c' t ϑ P := fun P => by
    rw [w417466, w377777, w970366, ← Function.comp_assoc, hxφ]; rfl
  have w072002 : ∀ P, w930919 (algebraMap ℚ K' ∘ c') (x' ∘ v456095 𝓛) w769879 P = 0 → w930919 c' t ϑ P = 0 := by
    intro P h
    have : w930919 w929975 (xA ∘ v456095 𝓛) w780317 P = 0 := Subtype.ext (by rw [hsub]; exact h)
    rw [← hspec, this, map_zero]
  have w434634 : ∀ l, w930919 c' t ϑ B * x l = w930919 c' t ϑ (A' l) := fun l => by
    have : w930919 w929975 (xA ∘ v456095 𝓛) w780317 B * xA l = w930919 w929975 (xA ∘ v456095 𝓛) w780317 (A' l) :=
      Subtype.ext (by push_cast; rw [hsub, hsub]; exact hAx l)
    have := congrArg z'.φ this
    rwa [map_mul, hspec, hspec, hxA] at this
  have w002500 : w930919 c' t ϑ W = 0 := w072002 W w547309
  have w311165 : ∀ q, ((w021680 w929975 (xA ∘ v456095 𝓛) q : z'.A) : K') = w021680 (algebraMap ℚ K' ∘ c') (x' ∘ v456095 𝓛) q :=
    fun q => by rw [← Subring.coe_subtype, w377777]; rfl
  have w339415 : ∀ q, z'.φ (w021680 w929975 (xA ∘ v456095 𝓛) q) = w021680 c' t q := fun q => by
    rw [w377777, w970366, ← Function.comp_assoc, hxφ]; rfl
  have w244452 : 1 ≤ 𝓛.v319926 := by
    unfold v963597.v319926
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => w163626.w552000 (𝓛.c k)
    linarith
  have hc' : ∀ k, ht (c' k) ≤ G g * 𝓛.v319926 := w915272.2.2
  have hsum' : 1 + ∑ k, ht (c' k) ≤ (1 + G g * G g) * 𝓛.v319926 := by
    have h1 : ∑ k, ht (c' k) ≤ card γ' * (G g * 𝓛.v319926) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => hc' k
    have hcard : (card γ' : ℝ) ≤ G g := by exact_mod_cast w915272.2.1
    have h0 : (0 : ℝ) ≤ G g * 𝓛.v319926 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hcard h0]
  have hb := w656114 w424931 g
  have hmono := w424931.1.1
  have hrel : ∀ n b, G g ≤ n → n ≤ G (G g) → w596923 n b →
      w930919 (algebraMap ℚ K' ∘ c') (x' ∘ v456095 𝓛) w769879 b ≠ 0 →
      w930919 c' t ϑ b = 0 → w739731 (G' g) (G' g * 𝓛.v319926) t := by
    intro n b hn1 hn2 hb' w713276 hz
    obtain ⟨q, b'', hqb, -, w190203, w221290⟩ := hInv n K' γ' (Fin 𝓛.s) _ _ w769879 W b w295639 (w069882 w703229 hn1) hb'
      w547309 w159613 w713276
    have hqt : w021680 c' t q = 0 := by
      have e1 : w021680 w929975 (xA ∘ v456095 𝓛) q = w930919 w929975 (xA ∘ v456095 𝓛) w780317 b'' * w930919 w929975 (xA ∘ v456095 𝓛) w780317 b :=
        Subtype.ext (by push_cast; rw [w311165, hsub, hsub]; exact w221290)
      have e2 := congrArg z'.φ e1
      rwa [map_mul, hspec, hspec, hz, mul_zero, w339415] at e2
    obtain ⟨H, h0, hd, hc, hz'⟩ := w948623 w465117 c' hqb w190203 hqt
    have w875819 : G (G n) ≤ G (G (G (G g))) := hmono (hmono hn2)
    refine ⟨H, h0, hd.trans ((hmono hn2).trans hb.2.1), fun α => (hc α).trans ?_, hz'⟩
    calc (G (G n) : ℝ) * (1 + ∑ k, ht (c' k)) ≤ G (G (G (G g))) * ((1 + G g * G g) * 𝓛.v319926) :=
          mul_le_mul (by exact_mod_cast w875819) hsum'
            (by have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => w163626.w552000 (c' k); linarith)
            (by positivity)
      _ = ((G (G (G (G g))) * (1 + G g * G g) : ℕ) : ℝ) * 𝓛.v319926 := by push_cast; ring
      _ ≤ G' g * 𝓛.v319926 := mul_le_mul_of_nonneg_right (by exact_mod_cast hb.1) (by linarith)
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap ℚ K').injective
  have w922682 := w430096 w424931.1 (G g)
  have w839725 : g ≤ G g := by nlinarith [w430096 w424931.1 g]
  by_cases w670538 : w930919 c' t ϑ B = 0
  · exact Or.inl (hrel (G g) B le_rfl (by nlinarith) w287275 hB0 w670538)
  by_cases w937041 : w930919 c' t ϑ (Polynomial.derivative W) = 0
  · exact Or.inl (hrel (2 * G g) _ (by omega) (by nlinarith) (w008342 w703229)
      (v341076 _ _ _ w295639 w547309 w159613) w937041)
  right
  have w721131 : w156643.v724479 ⟨W, B, A', w295639⟩ c' t ϑ = x :=
    funext fun l => by rw [w156643.v724479, ← w434634 l, mul_div_cancel_left₀ _ w670538]
  have w833284 : ∀ i, v992012 g (ρ i) := fun i => w251357 Sum.inr_injective (hρ i ▸ hsize.2.2 i)
  have hreg : w156643.v703907 ⟨W, B, A', w295639⟩ c' t ϑ := ⟨w002500, w937041, fun l => by rw [w721131]; exact w552858.ne_zero l⟩
  have w992962 : ∀ i, aeval x' (ρ i) = 0 := fun i => by
    have := w579418 (.inr i) (by simp [hT, v456095])
    simpa [w215121, hρ i, aeval_rename] using this
  refine ⟨γ', inferInstance, ⟨W, B, A', w295639⟩, c', ϑ, ⟨w915272.2.1.trans hb.2.2, w069882 w703229 hb.2.2,
    w069882 w287275 hb.2.2, fun l => w069882 (w914168 l) hb.2.2,
    fun i => w450958.w586498 (le_trans w839725 hb.2.2) (w833284 i)⟩, fun k => (hc' k).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hb.2.2) (by linarith)),
    w304258 _ ρ c' 𝓛.e x' w769879 w603313 w159613 w547309 hB0 hAx w992962, hreg, w721131,
    ⟨θ, 1, w450958.w586498 hb.2.2 hθ, ⟨by simp, by simp; exact Nat.one_le_two_pow⟩, by simp, by
      simp [ϑ, w021680, aeval_def]⟩, ?_, ?_⟩
  · refine hS σ r 𝓛 x V A γ' ⟨W, B, A', w295639⟩ c' j ϑ w915272.1 w552858 hreg w721131 ?_
    intro S _ _ t' θ w277923 w955620
    let A₂ : γ' ⊕ (σ ⊕ Fin r) → Polynomial (MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ) :=
      Sum.elim (fun k => B * Polynomial.C (X (.inl k))) A'
    have w919611 : (fun l => w930919 (algebraMap ℚ K' ∘ c') (x' ∘ v456095 𝓛) w769879 (A₂ l) /
        w930919 (algebraMap ℚ K' ∘ c') (x' ∘ v456095 𝓛) w769879 B) = Sum.elim (algebraMap ℚ K' ∘ c') x' := by
      funext l
      rcases l with k | l
      · simp only [A₂, Sum.elim_inl, w930919, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hB0 ⊢
        rw [mul_div_cancel_left₀ _ hB0]; simp [w021680]
      · simp only [A₂, Sum.elim_inr]; rw [← hAx l, mul_div_cancel_left₀ _ hB0]
    have w057870 : (fun l => w930919 (algebraMap ℚ S ∘ c') t' θ (A₂ l) *
        Ring.inverse (w930919 (algebraMap ℚ S ∘ c') t' θ B)) = Sum.elim (algebraMap ℚ S ∘ c')
          (fun l => w930919 (algebraMap ℚ S ∘ c') t' θ (A' l) *
            Ring.inverse (w930919 (algebraMap ℚ S ∘ c') t' θ B)) := by
      funext l
      rcases l with k | l
      · have w573381 := Ring.mul_inverse_cancel _ w955620
        simp only [A₂, Sum.elim_inl, w930919, Polynomial.eval₂_mul, Polynomial.eval₂_C] at w573381 ⊢
        rw [mul_comm (Polynomial.eval₂ _ _ B), mul_assoc, w573381, mul_one]; simp [w021680]
      · rfl
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ Set.range (v456095 𝓛)
      · exact Or.inr hi
      left
      have w941877 : i ∉ T := by
        rw [hT, Finset.mem_map]; rintro ⟨b, -, hb'⟩; exact hi ⟨b, hb'⟩
      have w029106 : aeval (Sum.elim (algebraMap ℚ K' ∘ c') x') (rename (Sum.map j id) (w215121 𝓛 i)) = 0 := by
        rw [aeval_rename]
        have heq : Sum.elim (algebraMap ℚ K' ∘ c') x' ∘ Sum.map j id = Sum.elim (algebraMap ℚ K' ∘ 𝓛.c) x' := by
          funext l; rcases l with k | l
          · simp [← w915272.1]
          · rfl
        rw [heq]; exact w579418 i w941877
      have hgen : w930919 (algebraMap ℚ K' ∘ c') (x' ∘ v456095 𝓛) w769879
          (w149695 B A₂ (rename (Sum.map j id) (w215121 𝓛 i))) = 0 := by
        rw [w376422 _ _ _ _ _ _ hB0, w919611, w029106, mul_zero]
      have h := w971469 c' w603313 w295639 w159613 w547309 hgen t' θ w277923
      rw [w494387 _ _ _ _ _ _ w955620, w057870] at h
      exact (w955620.pow _).mul_right_eq_zero.1 h
    · have hgen : w930919 (algebraMap ℚ K' ∘ c') (x' ∘ v456095 𝓛) w769879
          (A' (v456095 𝓛 i) - B * Polynomial.C (X (.inr i))) = 0 := by
        have := hAx (v456095 𝓛 i)
        simp only [w930919, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at this ⊢
        rw [← this]; simp [w021680]
      have h := w971469 c' w603313 w295639 w159613 w547309 hgen t' θ w277923
      simp only [w930919, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
      have w573381 := Ring.mul_inverse_cancel _ w955620
      simp only [w930919] at w573381 ⊢
      rw [sub_eq_zero.1 h, mul_right_comm, w573381, one_mul]
      simp [w021680]
  · intro E _ _ z t₀ w741417 h hz w093338 w669670
    exact hP a G G' w424931 w465117 hInv γ' σ K' 𝓛.s r g ⟨W, B, A', w295639⟩ ρ c' (x' ∘ v456095 𝓛) w769879 t ϑ 𝓛.v319926
      ha ⟨w915272.2.1, w703229, w287275, w914168, fun i => w450958.w586498 w839725 (w833284 i)⟩ w244452 hc' w603313
      w547309 w159613 hreg E z t₀ w741417 h hz w093338 w669670

end w303081
end w439130.V.v817492
