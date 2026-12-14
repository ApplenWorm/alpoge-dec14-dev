import P.M03113
import P.M90787
import P.M20123

noncomputable section
namespace w439130.v262029.v819083.w964330
open MvPolynomial NumberField w351061 w439130.V w439130.V.w618655 w439130.V.v817492 w439130.V.v817492.w548160
open w439130.V.v817492.w720699 w439130.V.v817492.w303081
open w439130.V.w214750.v126221 (subst)
open w439130.v274497 (w588642 v319926)
open Fintype (card)

namespace w817985

theorem w996008 {γ δ ι S : Type} [CommRing S] (c : γ ⊕ δ → S) (t : ι → S)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    w021680 c t (rename (Sum.map Sum.inl id) q) = w021680 (c ∘ Sum.inl) t q := by
  simp only [w021680, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext l
  rcases l with k | k <;> rfl

theorem w999307 {γ δ ι S : Type} [CommRing S] (c : γ ⊕ δ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w930919 c t θ (P.map (rename (Sum.map Sum.inl id)).toRingHom) = w930919 (c ∘ Sum.inl) t θ P := by
  have h : (w021680 c t).comp (rename (Sum.map Sum.inl id) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] _).toRingHom =
      w021680 (c ∘ Sum.inl) t :=
    RingHom.ext fun q => w996008 c t q
  simp only [w930919, Polynomial.eval₂_map, h]

theorem w830596 {σ τ : Type} {n : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (f : σ → τ)
    (h : w596923 n P) : w596923 n (P.map (rename f).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans h.1, fun k => by
    rw [Polynomial.coeff_map]; exact w450958.w903527 (h.2 k) f⟩

theorem w652693 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (h : w739731 e r t) (he : e ≤ e') (hr : r ≤ r') : w739731 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

theorem w666759 {γ σ : Type} [Fintype γ] {s r n n' : ℕ} {𝒮 : w156643 γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (h : 𝒮.v074912 ρ n) (hn : n ≤ n') : 𝒮.v074912 ρ n' :=
  ⟨h.1.trans hn, w069882 h.2.1 hn, w069882 h.2.2.1 hn, fun l => w069882 (h.2.2.2.1 l) hn,
    fun i => w450958.w586498 hn (h.2.2.2.2 i)⟩

theorem w751078 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (g i : ℕ) : (G^[i] g + 2) ^ 2 ≤ G^[i + 1] g := by
  rw [Function.iterate_succ_apply']
  exact w430096 hG _

theorem v312080 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] g ≤ G^[j] g :=
  (monotone_nat_of_le_succ (f := fun i => G^[i] g) fun n => by nlinarith [w751078 hG g n]) h

theorem w475500 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (g : ℕ) {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    G^[i] g * G^[j] g ≤ G^[k + 1] g := by
  have h1 := v312080 hG g hi
  have h2 := v312080 hG g hj
  have h3 := w751078 hG g k
  nlinarith [Nat.mul_le_mul h1 h2]

theorem w502763 {p q U h k : ℝ} (hp : 0 ≤ p) (hq : 1 ≤ q) (hpq : p * q ≤ U) (hh : 1 ≤ h) (hk : 0 ≤ k) :
    p * (q * h + k) ≤ U * (h + k) := by
  have e1 : p * k ≤ p * q * k := by nlinarith [mul_le_mul_of_nonneg_left hq hp]
  have e2 : p * q * (h + k) ≤ U * (h + k) := mul_le_mul_of_nonneg_right hpq (by linarith)
  nlinarith

end w817985

open w817985

theorem w333848 : w314058 := by
  intro w148780 w695223 w266954 hV w513829 hS w835852 w208960 w721318 w333706 a G G' w424931 w465117 _ w319278 hInv hFH F _ _ σ _ _ r 𝓛 c₀ g x V A ρ ha
    hρ hsize w552858 t
  have hG := w424931.1
  let z₀ : w439130.V.v294081 F F := ⟨⊤, (⊤ : Subring F).subtype⟩
  have w107972 : z₀.val ∘ c₀ = c₀ := funext fun k => by simp [w439130.V.v294081.val, z₀]
  have het := w513829 F σ r 𝓛 c₀ x V A w552858
  obtain ⟨K', _, _, x', z', -, hF, hx', w579418, hind, -⟩ := w333706 F F 𝓛.γ (σ ⊕ Fin r) z₀ c₀
    (Finset.univ.map (v456095 𝓛)) (w215121 𝓛) x (fun k => trivial) (by simp [z₀]) (by rw [w107972]; exact het)
  set T := Finset.univ.map (v456095 𝓛) with hT
  have hφ : ∀ {y : K'} (h : y ∈ z'.A), z'.φ ⟨y, h⟩ = z'.val y := fun h => by
    simp [w439130.V.v294081.val, h]
  let xA : σ ⊕ Fin r → z'.A := fun l => ⟨x' l, (hx' l).1⟩
  have hxA : ∀ l, z'.φ (xA l) = x l := fun l => by rw [hφ]; exact (hx' l).2
  have hq : ∀ q : F, algebraMap F K' q ∈ z'.A ∧ z'.val (algebraMap F K' q) = q := fun q => by
    have := hF q trivial; simpa [w439130.V.v294081.val, z₀] using this
  let w255117 : F → z'.A := fun q => ⟨algebraMap F K' q, (hq q).1⟩
  have w004919 : ∀ q, z'.φ (w255117 q) = q := fun q => by rw [hφ]; exact (hq q).2
  have w142519 : w991101 T (fun i => subst c₀ (w215121 𝓛 i)) x' := by
    refine w695223 F 𝓛.γ (σ ⊕ Fin r) K' z'.A z'.φ c₀ (w255117 ∘ c₀) (fun k => rfl) (fun k => w004919 _) T (w215121 𝓛) xA x hxA
      (fun i hi => ?_) het
    rw [← w675809.w880605]
    exact w579418 i hi
  have w603313 : AlgebraicIndependent F (x' ∘ v456095 𝓛) :=
    hind.comp (fun j => ⟨v456095 𝓛 j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩)
      (fun i j h => (v456095 𝓛).injective (congrArg Subtype.val h))
  have w317217 : ∀ i, v992012 g (w215121 𝓛 i) := by
    rintro (i | i)
    · exact w450958.w903527 (hsize.2.1 i) _
    · exact hsize.2.2 i
  have hsa : 𝓛.s ≤ a := by
    have := Fintype.card_le_of_embedding 𝓛.e
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨γ', _, c', j, θ, W, B, A', w915272, hθ, w703229, w287275, w914168, w295639, hgen⟩ := w319278 g 𝓛.s F K' 𝓛.γ (σ ⊕ Fin r) c₀
    (v456095 𝓛) (w215121 𝓛) x' (by simpa [Fintype.card_sum] using ha) hsize.1 w317217 w142519 w603313
  obtain ⟨w547309, w159613, hB0, hAx⟩ := hgen
  set w769879 := w021680 (algebraMap F K' ∘ c') x' θ with w208193
  have w244452 : 1 ≤ v319926 c₀ := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => w214750.v126221.w163626.w552000 (c₀ k)
    simp only [v319926]
    linarith
  have hc' : ∀ k, ht (c' k) ≤ G g * v319926 c₀ := w915272.2.2
  have w839725 : g ≤ G g := by nlinarith [w430096 hG g]
  have w596979 : 1 ≤ G g := by nlinarith [w430096 hG g]
  have hH : 1 ≤ (G g : ℝ) * v319926 c₀ := by
    have : (1 : ℝ) ≤ G g := by exact_mod_cast w596979
    nlinarith
  obtain ⟨δ, _, d, W₁, w236416, hδ, w252183, hd, w992532, w700141, w257393⟩ := w835852 a G hG w465117 hFH F K' γ' 𝓛.s (G g) c'
    (x' ∘ v456095 𝓛) w769879 W (G g * v319926 c₀) hsa w915272.2.1 w295639 w703229 hH hc' w603313 w547309 w159613
  set c'' : γ' ⊕ δ → F := Sum.elim c' d with w120835
  set B₁ := B.map (rename (Sum.map Sum.inl id) : MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ →ₐ[ℤ] _).toRingHom with hB₁
  set A₁ := fun l => (A' l).map (rename (Sum.map Sum.inl id) :
    MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ →ₐ[ℤ] MvPolynomial ((γ' ⊕ δ) ⊕ Fin 𝓛.s) ℤ).toRingHom with hA₁
  set θ₁ : MvPolynomial ((γ' ⊕ δ) ⊕ (σ ⊕ Fin r)) ℤ := rename (Sum.map Sum.inl id) θ with hθ₁
  have w655022 : w021680 (algebraMap F K' ∘ c'') x' θ₁ = w769879 := by
    rw [hθ₁, w996008]; rfl
  have w357077 : w930919 (algebraMap F K' ∘ c'') (x' ∘ v456095 𝓛) w769879 B₁ ≠ 0 := by
    rw [hB₁, w999307]; exact hB0
  have w147095 : ∀ l, w930919 (algebraMap F K' ∘ c'') (x' ∘ v456095 𝓛) w769879 B₁ * x' l =
      w930919 (algebraMap F K' ∘ c'') (x' ∘ v456095 𝓛) w769879 (A₁ l) := fun l => by
    rw [hB₁, hA₁, w999307, w999307]; exact hAx l
  set ϑ : F := w021680 c'' x θ₁ with w370961
  let w929975 : γ' ⊕ δ → z'.A := fun k => w255117 (c'' k)
  let w780317 : z'.A := w021680 w929975 xA θ₁
  have hsub : ∀ P, ((w930919 w929975 (xA ∘ v456095 𝓛) w780317 P : z'.A) : K') =
      w930919 (algebraMap F K' ∘ c'') (x' ∘ v456095 𝓛) w769879 P := fun P => by
    have h1 := w417466 z'.A.subtype w929975 (xA ∘ v456095 𝓛) w780317 P
    have h2 := w377777 z'.A.subtype w929975 xA θ₁
    simp only [Subring.coe_subtype] at h1 h2
    rw [h1, h2, ← w655022]; rfl
  have w970366 : z'.φ ∘ w929975 = c'' := funext fun k => w004919 _
  have hxφ : z'.φ ∘ xA = x := funext hxA
  have hspec : ∀ P, z'.φ (w930919 w929975 (xA ∘ v456095 𝓛) w780317 P) = w930919 c'' t ϑ P := fun P => by
    rw [w417466, w377777, w970366, ← Function.comp_assoc, hxφ]; rfl
  have w072002 : ∀ P, w930919 (algebraMap F K' ∘ c'') (x' ∘ v456095 𝓛) w769879 P = 0 → w930919 c'' t ϑ P = 0 := by
    intro P h
    have : w930919 w929975 (xA ∘ v456095 𝓛) w780317 P = 0 := Subtype.ext (by rw [hsub]; exact h)
    rw [← hspec, this, map_zero]
  have w434634 : ∀ l, w930919 c'' t ϑ B₁ * x l = w930919 c'' t ϑ (A₁ l) := fun l => by
    have : w930919 w929975 (xA ∘ v456095 𝓛) w780317 B₁ * xA l = w930919 w929975 (xA ∘ v456095 𝓛) w780317 (A₁ l) :=
      Subtype.ext (by push_cast; rw [hsub, hsub]; exact w147095 l)
    have := congrArg z'.φ this
    rwa [map_mul, hspec, hspec, hxA] at this
  have w002500 : w930919 c'' t ϑ W₁ = 0 := w072002 W₁ w992532
  have w311165 : ∀ q, ((w021680 w929975 (xA ∘ v456095 𝓛) q : z'.A) : K') = w021680 (algebraMap F K' ∘ c'') (x' ∘ v456095 𝓛) q :=
    fun q => by rw [← Subring.coe_subtype, w377777]; rfl
  have w339415 : ∀ q, z'.φ (w021680 w929975 (xA ∘ v456095 𝓛) q) = w021680 c'' t q := fun q => by
    rw [w377777, w970366, ← Function.comp_assoc, hxφ]; rfl
  have h12 : G g ≤ G (G g) := v312080 hG g (i := 1) (j := 2) (by norm_num)
  have h23 : (G (G g) + 2) ^ 2 ≤ G^[3] g := w751078 hG g 2
  have h2n : 2 * G (G g) ≤ G^[3] g := by nlinarith
  have w001370 : card (γ' ⊕ δ) ≤ G^[3] g := by
    rw [Fintype.card_sum]
    have : card γ' ≤ G g := w915272.2.1
    nlinarith
  have w702812 : ∀ k, ht (c'' k) ≤ G^[5] g * v319926 c₀ := by
    have w147580 : G g ≤ G^[5] g := v312080 hG g (i := 1) (j := 5) (by norm_num)
    have w238474 : G^[3] (G g) * G g ≤ G^[5] g := w475500 hG g (i := 4) (j := 1) (k := 4) (by norm_num)
      (by norm_num)
    rintro (k | k)
    · calc ht (c'' (.inl k)) = ht (c' k) := rfl
        _ ≤ G g * v319926 c₀ := hc' k
        _ ≤ G^[5] g * v319926 c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast w147580) (by linarith)
    · calc ht (c'' (.inr k)) = ht (d k) := rfl
        _ ≤ G^[3] (G g) * (G g * v319926 c₀) := hd k
        _ = ((G^[3] (G g) * G g : ℕ) : ℝ) * v319926 c₀ := by push_cast; ring
        _ ≤ G^[5] g * v319926 c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast w238474) (by linarith)
  have hsum : 1 + ∑ k, ht (c'' k) ≤ ((1 + G^[3] g * G^[5] g : ℕ) : ℝ) * v319926 c₀ := by
    have h1 : ∑ k, ht (c'' k) ≤ card (γ' ⊕ δ) * (G^[5] g * v319926 c₀) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => w702812 k
    have hcard : (card (γ' ⊕ δ) : ℝ) ≤ G^[3] g := by exact_mod_cast w001370
    have h0 : (0 : ℝ) ≤ G^[5] g * v319926 c₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hcard h0]
  have w004267 : G^[9] g ≤ G' g := w424931.2 g
  have w742092 : G^[7] g ≤ G^[9] g := v312080 hG g (by norm_num)
  have hrel : ∀ b, w596923 (2 * G (G g)) b → w930919 (algebraMap F K' ∘ c'') (x' ∘ v456095 𝓛) w769879 b ≠ 0 →
      w930919 c'' t ϑ b = 0 → w739731 (G' g) (G' g * v319926 c₀) t := by
    intro b hb' w713276 hz
    obtain ⟨q, b'', hqb, -, w190203, w221290⟩ := hInv (2 * G (G g)) K' (γ' ⊕ δ) (Fin 𝓛.s) _ _ w769879 W₁ b w236416
      (w069882 w252183 (by omega)) hb' w992532 w700141 w713276
    have hqt : w021680 c'' t q = 0 := by
      have e1 : w021680 w929975 (xA ∘ v456095 𝓛) q = w930919 w929975 (xA ∘ v456095 𝓛) w780317 b'' * w930919 w929975 (xA ∘ v456095 𝓛) w780317 b :=
        Subtype.ext (by push_cast; rw [w311165, hsub, hsub]; exact w221290)
      have e2 := congrArg z'.φ e1
      rwa [map_mul, hspec, hspec, hz, mul_zero, w339415] at e2
    have hR := w266954 G w465117 F (γ' ⊕ δ) K' 𝓛.s _ c'' (x' ∘ v456095 𝓛) q t hqb w190203 hqt
    have w520164 : G (2 * G (G g)) ≤ G^[4] g := hG.1 h2n
    have w748074 : G (G (2 * G (G g))) ≤ G^[5] g := hG.1 w520164
    have w329684 : G^[3] g * G^[5] g ≤ G^[6] g := w475500 hG g (by norm_num) (by norm_num)
    have w022138 : G^[5] g ≤ G^[6] g := v312080 hG g (by norm_num)
    have w710631 : (G^[6] g + 2) ^ 2 ≤ G^[7] g := w751078 hG g 6
    have hN : G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) ≤ G' g := by
      calc G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) ≤ (G^[6] g + 2) * (G^[6] g + 2) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ ≤ G' g := by nlinarith
    refine w652693 hR ?_ ?_
    · have : G^[4] g ≤ G^[9] g := v312080 hG g (by norm_num)
      omega
    · calc (G (G (2 * G (G g))) : ℝ) * (1 + ∑ k, ht (c'' k))
          ≤ G (G (2 * G (G g))) * (((1 + G^[3] g * G^[5] g : ℕ) : ℝ) * v319926 c₀) :=
            mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
        _ = ((G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) : ℕ) : ℝ) * v319926 c₀ := by push_cast; ring
        _ ≤ G' g * v319926 c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by linarith)
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap F K').injective
  have w415189 : w596923 (G g) B₁ := w830596 _ w287275
  have w704828 : ∀ l, w596923 (G g) (A₁ l) := fun l => w830596 _ (w914168 l)
  by_cases w670538 : w930919 c'' t ϑ B₁ = 0
  · exact Or.inl (hrel B₁ (w069882 w415189 (by omega)) w357077 w670538)
  by_cases w937041 : w930919 c'' t ϑ (Polynomial.derivative W₁) = 0
  · exact Or.inl (hrel _ (w008342 w252183) (v341076 _ _ _ w236416 w992532 w700141) w937041)
  right
  have w721131 : w156643.v724479 ⟨W₁, B₁, A₁, w236416⟩ c'' t ϑ = x :=
    funext fun l => by rw [w156643.v724479, ← w434634 l, mul_div_cancel_left₀ _ w670538]
  have w833284 : ∀ i, v992012 g (ρ i) := fun i => w251357 Sum.inr_injective (hρ i ▸ hsize.2.2 i)
  have hreg : w156643.v703907 ⟨W₁, B₁, A₁, w236416⟩ c'' t ϑ := ⟨w002500, w937041, fun l => by rw [w721131]; exact w552858.ne_zero l⟩
  have w992962 : ∀ i, aeval x' (ρ i) = 0 := fun i => by
    have := w579418 (.inr i) (by simp [hT, v456095])
    simpa [w215121, hρ i, aeval_rename] using this
  have h1 : G g ≤ G^[3] g := v312080 hG g (i := 1) (j := 3) (by norm_num)
  have w425544 : w156643.v074912 ⟨W₁, B₁, A₁, w236416⟩ ρ (G^[3] g) :=
    ⟨w001370, w069882 w252183 (by omega), w069882 w415189 h1, fun l => w069882 (w704828 l) h1,
      fun i => w450958.w586498 (by omega) (w833284 i)⟩
  have h3 : G^[3] g ≤ G' g := (v312080 hG g (by norm_num)).trans w004267
  have h5 : G^[5] g ≤ G' g := (v312080 hG g (by norm_num)).trans w004267
  refine ⟨γ' ⊕ δ, inferInstance, ⟨W₁, B₁, A₁, w236416⟩, c'', ϑ, w666759 w425544 h3, fun k => (w702812 k).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (by linarith)),
    hV F (γ' ⊕ δ) σ K' 𝓛.s r ⟨W₁, B₁, A₁, w236416⟩ ρ c'' 𝓛.e x' w769879 w603313 w700141 w992532 w357077 w147095 w992962, hreg, w721131,
    ⟨θ₁, 1, w450958.w586498 (h1.trans h3) (w450958.w903527 hθ _),
      ⟨by simp, by simp; exact Nat.one_le_two_pow⟩, by simp, by simp [ϑ, w021680, aeval_def]⟩, ?_, ?_⟩
  ·
    refine hS F σ r 𝓛 c₀ x V A (γ' ⊕ δ) ⟨W₁, B₁, A₁, w236416⟩ c'' (Sum.inl ∘ j) ϑ w915272.1 w552858 hreg w721131 ?_
    intro S _ _ t' θ' w277923 w955620
    let A₂ : (γ' ⊕ δ) ⊕ (σ ⊕ Fin r) → Polynomial (MvPolynomial ((γ' ⊕ δ) ⊕ Fin 𝓛.s) ℤ) :=
      Sum.elim (fun k => B₁ * Polynomial.C (X (.inl k))) A₁
    have w919611 : (fun l => w930919 (algebraMap F K' ∘ c'') (x' ∘ v456095 𝓛) w769879 (A₂ l) /
        w930919 (algebraMap F K' ∘ c'') (x' ∘ v456095 𝓛) w769879 B₁) = Sum.elim (algebraMap F K' ∘ c'') x' := by
      funext l
      rcases l with k | l
      · simp only [A₂, Sum.elim_inl, w930919, Polynomial.eval₂_mul, Polynomial.eval₂_C] at w357077 ⊢
        rw [mul_div_cancel_left₀ _ w357077]; simp [w021680]
      · simp only [A₂, Sum.elim_inr]; rw [← w147095 l, mul_div_cancel_left₀ _ w357077]
    have w057870 : (fun l => w930919 (algebraMap F S ∘ c'') t' θ' (A₂ l) *
        Ring.inverse (w930919 (algebraMap F S ∘ c'') t' θ' B₁)) = Sum.elim (algebraMap F S ∘ c'')
          (fun l => w930919 (algebraMap F S ∘ c'') t' θ' (A₁ l) *
            Ring.inverse (w930919 (algebraMap F S ∘ c'') t' θ' B₁)) := by
      funext l
      rcases l with k | l
      · have w573381 := Ring.mul_inverse_cancel _ w955620
        simp only [A₂, Sum.elim_inl, w930919, Polynomial.eval₂_mul, Polynomial.eval₂_C] at w573381 ⊢
        rw [mul_comm (Polynomial.eval₂ _ _ B₁), mul_assoc, w573381, mul_one]; simp [w021680]
      · rfl
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ Set.range (v456095 𝓛)
      · exact Or.inr hi
      left
      have w941877 : i ∉ T := by
        rw [hT, Finset.mem_map]; rintro ⟨b, -, hb'⟩; exact hi ⟨b, hb'⟩
      have w029106 : aeval (Sum.elim (algebraMap F K' ∘ c'') x') (rename (Sum.map (Sum.inl ∘ j) id) (w215121 𝓛 i)) = 0 := by
        rw [aeval_rename]
        have heq : Sum.elim (algebraMap F K' ∘ c'') x' ∘ Sum.map (Sum.inl ∘ j) id =
            Sum.elim (algebraMap F K' ∘ c₀) x' := by
          funext l; rcases l with k | l
          · simp [c'', ← w915272.1]
          · rfl
        rw [heq]; exact w579418 i w941877
      have hgen : w930919 (algebraMap F K' ∘ c'') (x' ∘ v456095 𝓛) w769879
          (w149695 B₁ A₂ (rename (Sum.map (Sum.inl ∘ j) id) (w215121 𝓛 i))) = 0 := by
        rw [w376422 _ _ _ _ _ _ w357077, w919611, w029106, mul_zero]
      have h := w148780 F (γ' ⊕ δ) (Fin 𝓛.s) K' S c'' (x' ∘ v456095 𝓛) w769879 W₁ _ w603313 w236416 w700141 w992532 hgen t' θ' w277923
      rw [w494387 _ _ _ _ _ _ w955620, w057870] at h
      exact (w955620.pow _).mul_right_eq_zero.1 h
    · have hgen : w930919 (algebraMap F K' ∘ c'') (x' ∘ v456095 𝓛) w769879
          (A₁ (v456095 𝓛 i) - B₁ * Polynomial.C (X (.inr i))) = 0 := by
        have := w147095 (v456095 𝓛 i)
        simp only [w930919, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at this ⊢
        rw [← this]; simp [w021680]
      have h := w148780 F (γ' ⊕ δ) (Fin 𝓛.s) K' S c'' (x' ∘ v456095 𝓛) w769879 W₁ _ w603313 w236416 w700141 w992532 hgen t' θ' w277923
      simp only [w930919, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
      have w573381 := Ring.mul_inverse_cancel _ w955620
      simp only [w930919] at w573381 ⊢
      rw [sub_eq_zero.1 h, mul_right_comm, w573381, one_mul]
      simp [w021680]
  ·
    intro E _ _ z t₀ w741417 h hz w093338 w669670
    have w256699 : 1 ≤ (G^[5] g : ℝ) * v319926 c₀ := by
      have : (1 : ℝ) ≤ G^[5] g := by exact_mod_cast w596979.trans (v312080 hG g (i := 1) (j := 5) (by norm_num))
      nlinarith
    rcases w721318 w148780 a G hG (w208960 w148780 a G hG hInv w465117) F (γ' ⊕ δ) σ 𝓛.s r (G^[3] g) ⟨W₁, B₁, A₁, w236416⟩ ρ c'' t ϑ
        (G^[5] g * v319926 c₀) K' (x' ∘ v456095 𝓛) w769879 ha w425544 w256699 w702812 hreg w603313 w992532 w257393 E z t₀ w741417 h hz w093338
        w669670 with hR | hR
    · left
      have h7 : G^[4] (G^[3] g) = G^[7] g := (Function.iterate_add_apply G 4 3 g).symm
      have w498488 : G^[7] g * G^[5] g ≤ G^[8] g := w475500 hG g (by norm_num) (by norm_num)
      have w002413 : G^[8] g ≤ G^[9] g := v312080 hG g (by norm_num)
      refine w652693 hR (by rw [h7]; omega) ?_
      rw [h7]
      have w801816 : (1 : ℝ) ≤ G^[5] g := by exact_mod_cast w596979.trans (v312080 hG g (i := 1) (j := 5) (by norm_num))
      have w958845 : ((G^[7] g : ℕ) : ℝ) * G^[5] g ≤ G' g := by exact_mod_cast w498488.trans (w002413.trans w004267)
      exact w502763 (Nat.cast_nonneg _) w801816 w958845 w244452 (abs_nonneg h)
    · exact Or.inr hR

end w439130.v262029.v819083.w964330
