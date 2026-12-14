import P.M18404
import P.M04010
import P.M33370
import P.M92991
import P.M15014

noncomputable section
namespace w439130.w906888.w487073.w451509.w855599
open MvPolynomial NumberField Module w439130.V
open w439130.V.v801307 (specialize)
open w439130.V.w618655 (v992012)
open w439130.V.w618655.v477383.w454415 (w721313 w815197 w522420)
open w439130.V.w618655.v074912.w466299 (w996726 w248387 w586498)
open w439130.V.w618655.w798481.w134627 (w903527)
open w439130.V.v801307.w739217 (w380003 w071000)

variable {γ α β σ μ : Type}

def w824710 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (γ ⊕ v409706 α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl _) => X (.inr (.inr (.inl 1))) -
      (1 + X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e)
          (monomial (mon i) 1) +
        X (.inr (.inr (.inl 2))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem w878584 {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R)
    (q : β ⊕ Unit ⊕ μ × μ) :
    specialize c (w824710 den num e E mon q) =
      w101214 (specialize c den) (fun l => specialize c (num l)) e E mon q := by
  have hX : ∀ v : v409706 α β μ, specialize c
      (X (Sum.inr v) : MvPolynomial (γ ⊕ v409706 α β μ) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ v409706 α β μ) ℤ, specialize c (P - Q) =
      specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have w081924 : ∀ P Q : MvPolynomial (γ ⊕ v409706 α β μ) ℤ, specialize c (P + Q) =
      specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ v409706 α β μ) ℤ, specialize c (P * Q) =
      specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have w462571 : ∀ (P : MvPolynomial (γ ⊕ v409706 α β μ) ℤ) (m : ℕ), specialize c (P ^ m) =
      specialize c P ^ m :=
    fun P m => map_pow _ P m
  have w313712 : specialize c (1 : MvPolynomial (γ ⊕ v409706 α β μ) ℤ) = 1 := map_one _
  rcases q with l | _ | ⟨b, i⟩
  · simp only [w824710, w101214, hsub, hmul, hX, w380003]
  · simp only [w824710, w101214, hsub, w081924, hmul, w462571, w313712, hX, w380003]
  · simp only [w824710, w101214, hsub, w081924, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ v409706 α β μ) =
        Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      w071000]
    simp

theorem w002415 {τ : Type} : v992012 0 (1 : MvPolynomial τ ℤ) := by
  have h := w522420 (τ := τ) 0
  simpa using h

theorem w266155 {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (hP : v992012 g P) (m : ℕ) :
    v992012 (g * m) (P ^ m) := by
  induction m with
  | zero => simpa using (w002415 (τ := τ))
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact w248387 ih hP

theorem w595856 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) {g : ℕ} (hg : 1 ≤ g) (hden : v992012 g den)
    (hnum : ∀ l, v992012 g (num l))
    (hE : E ≤ g) (w295639 : ∀ i, (mon i).degree ≤ g) (q : β ⊕ Unit ⊕ μ × μ) :
    v992012 (g * g + g + 4) (w824710 den num e E mon q) := by
  have w109029 : g * E ≤ g * g := Nat.mul_le_mul_left g hE
  rcases q with l | _ | ⟨b, i⟩
  · simp only [w824710]
    exact w586498 (by omega) (w815197 (w248387 (w903527 _ hden) (w721313 _))
      (w586498 (by omega) (w903527 _ (hnum l))))
  · simp only [w824710]
    have h1 := w248387 (w721313 (Sum.inr (Sum.inr (Sum.inl 0)) : γ ⊕ v409706 α β μ))
      (w266155 (w903527 (Sum.map id (Sum.inl ∘ Sum.inl)) hden) E)
    have h2 := w996726 (w586498 (Nat.zero_le (1 + g * E)) w002415) h1
    exact w586498 (by omega) (w815197
        (w586498 (by omega : 1 ≤ 1 + g * E + 1) (w721313 _)) h2)
  · simp only [w824710]
    have h1 := w248387 (w721313 (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) :
        γ ⊕ v409706 α β μ))
      (w903527 (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (w522420 (mon i)))
    have h2 := w248387 (w721313 (Sum.inr (Sum.inr (Sum.inl 2)) : γ ⊕ v409706 α β μ))
      (w721313 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ v409706 α β μ))
    have h3 := w996726 (w586498 (by have := w295639 i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (w586498 (by omega : 1 + 1 ≤ g + 1) h2)
    exact w586498 (by nlinarith) (w815197
        (w586498 (by omega : 1 ≤ g + 1 + 1) (w721313 _)) h3)

theorem w420577 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (P : MvPolynomial (γ ⊕ α) ℤ) : map f (specialize c P) = specialize (f ∘ c) P := by
  unfold specialize
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => cases i <;> simp [hP]

theorem w089307 {F : Type} [Field F] [NumberField F] (w : ℕ) (hw : 1 ≤ w) :
    w370835 (w : 𝓞 F) = Real.log w := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
    rw [show (w : 𝓞 F) = algebraMap ℤ (𝓞 F)
        (w : ℤ) by simp, Algebra.norm_algebraMap, RingOfIntegers.rank]
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  unfold w370835 w439130.v023688
  rw [hnorm]
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right (one_le_pow₀ hw1), Real.log_pow]
  field_simp

theorem w983281 {p : ℕ} [Fact p.Prime] {x : v608917 p} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := hx.map WittVector.constantCoeff
  exact h.ne_zero

end w439130.w906888.w487073.w451509.w855599

end

noncomputable section
namespace w439130.w906888.w487073.w451509.w593024
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.w966260.v542217 v896959
open w439130.V.v801307 (specialize w363468 w094033 w692435)
open w439130.V.w618655 (v992012 w767388)
open w439130.V.w618655.v477383 (w709533)
open w439130.V.w618655.v477383.w454415 (w803328)
open w439130.v262029.w487073.w836271 (w609331 v248566 w921132)
open w439130.v262029.w487073.w836271.w975306 (w555382 w535460 w200685 w238956
  w177862)
open Fintype (card)
open w439130.w906888.w735106.v105787.w147839 (w509958 w936728)
open w439130.w906888.w487073.w451509.w855599 (w824710 w878584 w595856
  w420577 w089307 w983281)

def w534082 (G : ℕ → ℕ) (N n k a a' κ E c₀ : ℕ) : Prop :=
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (v608917 p)) (num : β → MvPolynomial α (v608917 p)) (e : σ → α) (u : α)
    (mon : μ → σ →₀ ℕ)
    (τ : v409706 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N →
        Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
        w363468 p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : v409706 α β μ → v608917 p,
      w546075 p n 3 k' x (w101214 den num e E mon) (w632513 u) (w001111 a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den *
          (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def w091420 (G : ℕ → ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F))
      (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), w067547 (G (card ι + card κ + n + s + k)) F ≤ ρ * J →
    (∀ l, w168457 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, w168457 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (w370835 (z (u j)) / J)) → M ≠ 0 →
        w370835 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* v608917 p), IsUnit (σ M) ∧ k < p ∧
      w546075 p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

theorem w577548 {c a' Γ s L J r₀ ε W g ι : ℝ} (w513829 : 0 < J) (hs : s = (L - r₀ * J + ε) / J)
    (hε : ε ≤ r₀ * J / 2) (w217322 : s ≤ W) (ha' : 0 ≤ a') (w782111 : 0 ≤ Γ)
    (hΓ : Γ = 2 * g * (c + a' * (W + 1) + 1))
    (hr₀ : r₀ * g = 1) (hι : ι ≤ 1) : c + (a' + Γ) * s + ι ≤ Γ * (L / J) := by
  have e1 : L / J = s + (r₀ * J - ε) / J := by rw [hs]; field_simp; ring
  have e2 : r₀ / 2 ≤ (r₀ * J - ε) / J := by rw [le_div_iff₀ w513829]; linarith
  have w694113 : Γ * (r₀ / 2) = c + a' * (W + 1) + 1 := by
    rw [hΓ]; linear_combination (c + a' * (W + 1) + 1) * hr₀
  have w033666 : a' * s ≤ a' * (W + 1) := mul_le_mul_of_nonneg_left (by linarith) ha'
  have w574061 := mul_le_mul_of_nonneg_left e2 w782111
  have w727708 : (a' + Γ) * s = a' * s + Γ * s := by ring
  rw [e1, mul_add]
  linarith

set_option maxHeartbeats 1600000 in
theorem w878331 (w727006 : w155274) (cancel : w668615) {G : ℕ → ℕ} (hG : w767388 G)
    (bound : w709533 G) (short : w369845 G)
    {γ α β σ : Type} [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g c₀ W Γ k' B : ℕ)
    (r₀ ρ ρ' : ℝ)
    [DecidableEq (w803328 σ κ)] (hn : 0 < n) (hg : 1 ≤ g) (hden : v992012 g den)
    (hnum : ∀ l, v992012 g (num l)) (hE : E ≤ g) (hκ : κ ≤ g) (hc₀ : w534082 G g n k a a' κ E c₀)
    (hW : W = κ * k + G (card (w803328 σ κ)) + 2)
    (hΓ : Γ = 2 * g * (c₀ * k + a' * (W + 1) + 1))
    (hk' : G (g + n + k + a + a' + κ + E + Γ) + (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W +
      G (card (w803328 σ κ)) + k + G g * (k + 1) +
      card (w803328 σ κ) * (W + G (card (w803328 σ κ))) +
          (card (w803328 σ κ)).factorial +
      (g * g + g + 4)) ≤ k')
    (w694965 : w091420 G (v409706 α β (w803328 σ κ))
        (β ⊕ Unit ⊕ w803328 σ κ × w803328 σ κ)
      n 3 k' ρ')
    (hB1 : 1 ≤ B) (w886819 : G (card (v409706 α β (w803328 σ κ)) +
      card (β ⊕ Unit ⊕ w803328 σ κ × w803328 σ κ) + n + 3 + k') ≤ B)
    (hρ : 0 < ρ) (w653026 : ρ ≤ 1) (w318309 : ρ * (2 * g * (G (card (w803328 σ κ)) + 1)) ≤ 1)
    (w178376 : ρ * G (g * g + g + 4) ≤ ρ') (w052486 : ρ ≤ ρ') (hr₀ : r₀ * g = 1) :
    ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      w505932 den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * w370835 (z (.inl u)) →
      (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* v608917 p), k < p → IsUnit (s M) →
        w445050 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
        w363468 p _ n (specialize (s ∘ c) den)
            (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
      w094033 κ (r₀ * J) fun i => z (.inl (e i)) := by
  intro F _ _ J γ' c z τ M hP hγ' w619423 w225853
  by_contra hno
  set μ := w803328 σ κ with hμ
  set cs := G (card μ) with hcs
  set m := card μ with hm
  have hl := w692435 F
  obtain ⟨hfE, w862524⟩ := w727006 F
  have w527309 : 1 ≤ w697787 F := hfE ▸ (w862524 1).1
  have w454577 : w697787 F ≤ ρ * J := by rw [← hfE]; exact ((w862524 1).2.2 B hB1).trans hP.w630835
  have w632629 : 0 < J := pos_of_mul_pos_right (by linarith) hρ.le
  have w347347 : ρ * J ≤ J := mul_le_of_le_one_left w632629.le w653026
  have w285646 : 1 ≤ ρ * J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have w814867 : w697787 F ≤ J := by linarith
  have w082498 : r₀ = 1 / g := (eq_div_iff (by positivity)).2 hr₀
  have w616410 : 0 < r₀ := by rw [w082498]; positivity
  have w160203 : r₀ ≤ 1 := by rw [w082498, div_le_one (by positivity)]; exact_mod_cast hg
  have w045678 : ∀ x : 𝓞 F, 0 ≤ w168457 x := fun x => (hl.2 x 0).2.2.2.1
  have hz : ∀ l, w168457 (z l) ≤ k * J := fun l =>
    (hP.size l).1.trans (mul_le_mul_of_nonneg_right (hP.size l).2 w632629.le)
  have w551961 : ∀ l, 0 ≤ τ l := fun l => (mul_nonneg_iff_of_pos_right w632629).1
      ((w045678 _).trans (hP.size l).1)
  have w075897 := hG.w188650 (g + n + k + a + a' + κ + E + Γ)
  have hkk' : k ≤ k' := by omega
  have w633556 : a ≤ k' := by omega
  have w095302 : Γ ≤ k' := by omega
  have w935428 : g * g + g + 4 ≤ k' := by omega
  have hK1 : ((c₀ * k + 4 + E * (G g * (k + 1)) : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast (show _ ≤ k' by omega)
  have hK2 : ((2 * W + cs : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show _ ≤ k' by omega)
  have w156710 : ((k + G g * (k + 1) + m * (W + cs) + m.factorial : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast (show _ ≤ k' by omega)
  push_cast at hK1 hK2 w156710
  have w176928 : (1 : ℝ) ≤ k' := by exact_mod_cast (show 1 ≤ k' by omega)
  have hinv : 1 / (k' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact w176928
  have w638893 : (W : ℝ) = κ * k + cs + 2 := by rw [hW]; push_cast; ring
  have w520645 : (Γ : ℝ) = 2 * g * (c₀ * k + a' * (W + 1) + 1) := by rw [hΓ]; push_cast; ring
  set y : μ → 𝓞 F := fun i => (i.1).prod fun j m => z (.inl (e j)) ^ m with w198322
  have hy : ∀ i, w168457 (y i) ≤ κ * k * J := fun i => by
    have h := w238956 w692435 i.1 (fun j => z (.inl (e j))) (B := k * J) fun j => hz _
    rw [i.2, ← mul_assoc] at h
    exact h
  have hrel : ∀ cc : μ → 𝓞 F, (∀ i, w168457 (cc i) ≤ r₀ * J) → ∑ i, cc i * y i = 0 → cc = 0 := by
    intro cc hcc hsum
    by_contra w713276
    exact hno (w609331 σ μ κ Subtype.val Subtype.val_injective (fun b => b.2) F
        (fun j => z (.inl (e j)))
      (r₀ * J) cc (by positivity) hcc w713276 hsum)
  obtain ⟨C, w579527, hC⟩ := short μ
  have w629137 : (0 : ℝ) ≤ cs := Nat.cast_nonneg _
  have w149738 : 0 ≤ w697787 F := by linarith
  have w674920 : C * w697787 F ≤ cs * w697787 F := mul_le_mul_of_nonneg_right w579527 w149738
  have w420212 : (cs : ℝ) * ρ ≤ r₀ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left w318309 w616410.le
    have h2 : r₀ * (ρ * (2 * g * ((cs : ℝ) + 1))) = 2 * ((cs : ℝ) * ρ) + 2 * ρ := by
      linear_combination (2 * ρ * (cs + 1)) * hr₀
    linarith only [h1, h2, hρ]
  have w620210 : (cs : ℝ) * w697787 F ≤ r₀ * J / 2 := by
    have h1 := mul_le_mul_of_nonneg_left w454577 w629137
    have h2 := mul_le_mul_of_nonneg_right w420212 w632629.le
    have h3 : (cs : ℝ) * (ρ * J) = cs * ρ * J := by ring
    have h4 : r₀ / 2 * J = r₀ * J / 2 := by ring
    linarith only [h1, h2, h3, h4]
  have w403122 : 0 ≤ r₀ * J := by positivity
  set w842811 : ℝ := r₀ * J + κ * k * J + cs * w697787 F with w244328
  have w621161 : 0 ≤ w842811 := by
    have : (0 : ℝ) ≤ κ * k * J := by positivity
    have : 0 ≤ (cs : ℝ) * w697787 F := mul_nonneg w629137 w149738
    linarith
  set w : ℕ := ⌈Real.exp w842811⌉₊ with w381514
  have w603626 : 1 ≤ Real.exp w842811 := Real.one_le_exp w621161
  have w416062 : Real.exp w842811 ≤ w := Nat.le_ceil _
  have hw1 : 1 ≤ w := by exact_mod_cast w603626.trans w416062
  have w398848 : (0 : ℝ) < w := by exact_mod_cast hw1
  have w076994 : w842811 ≤ Real.log w := (Real.log_exp w842811).symm.le.trans
      (Real.log_le_log (Real.exp_pos _) w416062)
  have w751901 : Real.log w ≤ w842811 + 1 := by
    have w827890 : (w : ℝ) < Real.exp w842811 + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (w : ℝ) ≤ Real.exp (w842811 + 1) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos w842811).le
      linarith
    exact (Real.log_le_log w398848 h2).trans (Real.log_exp _).le
  have w806265 : (cs : ℝ) * w697787 F ≤ cs * J := mul_le_mul_of_nonneg_left w814867 w629137
  have w374048 : r₀ * J ≤ J := mul_le_of_le_one_left w632629.le w160203
  have w124252 : Real.log w ≤ W * J := by
    have h : (W : ℝ) * J = κ * k * J + cs * J + 2 * J := by rw [w638893]; ring
    linarith only [w751901, w244328, w374048, w806265, hJ1, h]
  have w245665 : w168457 (w : 𝓞 F) = Real.log w := by
    have h := w535460 (F := F) w692435 w
    rw [h]
    unfold w439130.v023688
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hw1)]
  obtain ⟨t, v, w557112, hb⟩ := hC F y w (r₀ * J) (κ * k * J) w403122 hy (by linarith) hrel
  set mm : μ → μ → 𝓞 F := fun b i => t b * y i + (w : 𝓞 F) * v b i with w269811
  have hmm : ∀ b i, w168457 (mm b i) ≤ Real.log w - r₀ * J + cs * w697787 F := fun b i => by
    linarith [(hb b i).1]
  have w804688 : ∀ b i, w168457 (mm b i) ≤ (W + cs) * J := fun b i => by
    have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
    linarith only [hmm b i, w124252, w806265, w403122, h]
  have w475758 : ∀ b, w168457 (t b) ≤ 2 * W * J := fun b => by linarith [(hb b b).2.1]
  have w002246 : ∀ b i, w168457 (v b i) ≤ 2 * W * J := fun b i => by linarith [(hb b i).2.2]
  set D := w021680 c (z ∘ Sum.inl) den with w134855
  have w721902 : (0 : ℝ) ≤ k * J := by positivity
  have w506181 : J ≤ (k + 1) * J := by linarith only [w721902, show ((k : ℝ) + 1) * J = k * J + J by ring]
  have w492424 : (1 : ℝ) ≤ (k + 1) * J := hJ1.trans w506181
  have w348618 : w168457 D ≤ G g * ((k + 1) * J) :=
    ((bound γ α den g hden).2 F c ((k + 1) * J) w492424
        (fun j => (hP.small j).trans (w347347.trans w506181))).2
      (z ∘ Sum.inl) fun l => (hz (.inl l)).trans
          (by linarith only [w632629, show ((k : ℝ) + 1) * J = k * J + J by ring])
  have w523105 : (0 : ℝ) ≤ c₀ * k * J := by positivity
  have hXe : ((c₀ : ℝ) * k + 2) * J = c₀ * k * J + 2 * J := by ring
  have w076856 : 2 * w697787 F ≤ (c₀ * k + 2) * J := by linarith only [w814867, w523105, hXe]
  obtain ⟨a0, ha0, hU⟩ := cancel F (D ^ E) ((c₀ * k + 2) * J) (pow_ne_zero E hP.w330723) w076856
  set U := 1 + a0 * D ^ E with w119769
  have hUle : w168457 U ≤ (c₀ * k + 4 + E * (G g * (k + 1))) * J := by
    have h1 := (hl.2 1 (a0 * D ^ E)).2.1
    rw [w555382 w692435, max_eq_right (w045678 _)] at h1
    have h2 := (hl.2 a0 (D ^ E)).1
    have h3 := (w200685 w692435 D E).trans (mul_le_mul_of_nonneg_left w348618 (Nat.cast_nonneg E))
    have h4 : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
        c₀ * k * J + 2 * J + E * (G g * ((k + 1) * J)) + 2 * J := by ring
    linarith only [h1, h2, h3, h4, ha0, hJ1, hXe]
  have w543861 : (c₀ * k + 1) * J ≤ w370835 U := by
    have h : ((c₀ : ℝ) * k + 1) * J = c₀ * k * J + J := by ring
    linarith only [hU, hXe, h, hJ1]
  set x : v409706 α β μ → 𝓞 F := Sum.elim z (Sum.elim ![a0, U, (w : 𝓞 F)]
    (Sum.elim t fun q => if q.2.2 then mm q.1 q.2.1 else v q.1 q.2.1)) with w099048
  have w550566 : (W : ℝ) * J ≤ 2 * W * J := by
    have : (0 : ℝ) ≤ W * J := by positivity
    linarith
  have w031298 := mul_le_mul_of_nonneg_right hK2 w632629.le
  have w984379 : ∀ l, w168457 (x (.inr l)) ≤ k' * J := by
    have w591716 := mul_le_mul_of_nonneg_right hK1 w632629.le
    have w499687 : (2 * (W : ℝ) + cs) * J = 2 * W * J + cs * J := by ring
    have w206915 : (0 : ℝ) ≤ cs * J := by positivity
    rintro (i | b | ⟨b, i, _ | _⟩)
    · fin_cases i
      · show w168457 a0 ≤ k' * J
        have h : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
            c₀ * k * J + 2 * J + (2 * J + E * (G g * (k + 1)) * J) := by ring
        have : (0 : ℝ) ≤ E * (G g * (k + 1)) * J := by positivity
        linarith only [ha0, hXe, h, w591716, hJ1, this]
      · exact hUle.trans w591716
      · show w168457 (w : 𝓞 F) ≤ k' * J
        rw [w245665]
        linarith only [w124252, w550566, w031298, w499687, w206915]
    · show w168457 (t b) ≤ k' * J
      linarith only [w475758 b, w031298, w499687, w206915]
    · show w168457 (v b i) ≤ k' * J
      linarith only [w002246 b i, w031298, w499687, w206915]
    · show w168457 (mm b i) ≤ k' * J
      have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
      linarith only [w804688 b i, w031298, w499687, h, w550566]
  set w796490 : v409706 α β μ → ℝ := Sum.elim τ fun l => w168457 (x (.inr l)) / J with w951761
  have w455764 : ∀ l, w168457 (x l) ≤ w796490 l * J ∧ w796490 l ≤ k' := by
    rintro (l | l)
    · exact ⟨(hP.size l).1, (hP.size l).2.trans (by exact_mod_cast hkk')⟩
    · exact ⟨(div_mul_cancel₀ _ w632629.ne').symm.le, (div_le_iff₀ w632629).2 (w984379 l)⟩
  set rels : β ⊕ Unit ⊕ μ × μ → MvPolynomial (v409706 α β μ) (𝓞 F) :=
    fun q => specialize c (w824710 den num e E (Subtype.val : μ → σ →₀ ℕ) q) with w365912
  have w000881 : ∀ f, eval (z ∘ Sum.inl) (specialize c f) = w021680 c (z ∘ Sum.inl) f := fun f =>
    v248566 γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) f
  have w947881 : ∀ q, (rels q).totalDegree ≤ k' ∧ (∀ a, w168457 ((rels q).coeff a) ≤ ρ' * J) ∧
      eval x (rels q) = 0 := by
    intro q
    have hbq := bound γ (v409706 α β μ) (w824710 den num e E Subtype.val q) (g * g + g + 4)
      (w595856 den num e E Subtype.val hg hden hnum hE (fun i => i.2.trans_le hκ) q)
    refine ⟨(hbq.1 _ c).trans w935428, fun a => ((hbq.2 F c (ρ * J) w285646 hP.small).1 a).trans ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right w178376 w632629.le
      have h2 : ((G (g * g + g + 4) : ℕ) : ℝ) * (ρ * J) = ρ * G (g * g + g + 4) * J := by ring
      linarith only [h1, h2]
    · show eval x (specialize c (w824710 den num e E Subtype.val q)) = 0
      rw [w878584]
      rcases q with l | _ | ⟨b, i⟩
      · show eval x (rename (Sum.inl ∘ Sum.inl) (specialize c den) * X (Sum.inl (Sum.inr l)) -
          rename (Sum.inl ∘ Sum.inl) (specialize c (num l))) = 0
        rw [map_sub, map_mul, eval_rename, eval_rename, eval_X]
        show eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) - eval (z ∘ Sum.inl)
            (specialize c (num l)) = 0
        rw [w000881, w000881, hP.rel l, sub_self]
      · show eval x (X (Sum.inr (Sum.inl 1)) - (1 + X (Sum.inr (Sum.inl 0)) *
          rename (Sum.inl ∘ Sum.inl) (specialize c den) ^ E)) = 0
        rw [map_sub, map_add, map_one, map_mul, map_pow, eval_X, eval_X, eval_rename]
        show U - (1 + a0 * eval (z ∘ Sum.inl) (specialize c den) ^ E) = 0
        rw [w000881]
        exact sub_self _
      · show eval x (X (Sum.inr (Sum.inr (Sum.inr (b, i, true)))) - (X
            (Sum.inr (Sum.inr (Sum.inl b))) *
          rename (Sum.inl ∘ Sum.inl ∘ e) (monomial (Subtype.val i) 1) + X (Sum.inr (Sum.inl 2)) *
            X (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))) = 0
        rw [map_sub, map_add, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X, eval_rename,
            eval_monomial, one_mul]
        exact sub_self (mm b i)
  set w942729 : ℝ := (Real.log w - r₀ * J + cs * w697787 F) / J with w722329
  have w332802 : 0 ≤ w942729 := by
    have h1 : (0 : ℝ) ≤ κ * k * J := by positivity
    have h2 : 0 ≤ (cs : ℝ) * w697787 F := mul_nonneg w629137 w149738
    exact div_nonneg (by linarith only [w076994, w244328, h1, h2]) w632629.le
  have w086187 : w942729 ≤ W := by
    rw [w722329, div_le_iff₀ w632629]
    linarith only [w124252, w620210, w403122]
  set w142515 : ℕ → ℝ := fun j => match j with
    | 0 => c₀ * k
    | 1 => γ'
    | _ => c₀ * k + (a' + Γ) * w942729 with w586281
  have w398007 : ∀ j < 3, w001111 a Γ j ≤ k' ∧ 0 ≤ w142515 j ∧
      w142515 j + 1 / k' ≤ w001111 a Γ j * (w370835 (x (w632513 u j)) / J) := by
    intro j hj
    interval_cases j
    · refine ⟨show 1 ≤ k' by omega, show (0 : ℝ) ≤ c₀ * k by positivity, ?_⟩
      show (c₀ * k : ℝ) + 1 / k' ≤ ((1 : ℕ) : ℝ) * (w370835 U / J)
      rw [Nat.cast_one, one_mul, le_div_iff₀ w632629]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv ((c₀ : ℝ) * k)) w632629.le
      linarith only [this, w543861]
    · refine ⟨w633556, hγ', ?_⟩
      show γ' + 1 / k' ≤ (a : ℝ) * (w370835 (z (.inl u)) / J)
      rw [← mul_div_assoc, le_div_iff₀ w632629]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv γ') w632629.le
      linarith only [this, w619423]
    · refine ⟨w095302, show (0 : ℝ) ≤ c₀ * k + (a' + Γ) * w942729 by positivity, ?_⟩
      show (c₀ * k : ℝ) + (a' + Γ) * w942729 + 1 / k' ≤ (Γ : ℝ) * (w370835 (w : 𝓞 F) / J)
      rw [w089307 w hw1]
      exact w577548 w632629 w722329 w620210 w086187 (Nat.cast_nonneg _) (Nat.cast_nonneg _) w520645 hr₀ hinv
  have w646646 : M * D * (Matrix.of mm).det ≠ 0 := mul_ne_zero (mul_ne_zero hP.modulus.1 hP.w330723) w557112
  have w625586 : w370835 (M * D * (Matrix.of mm).det) ≤ k' * J := by
    rw [w509958 (mul_ne_zero hP.modulus.1 hP.w330723) w557112, w509958 hP.modulus.1 hP.w330723]
    have h1 := hP.modulus.2
    have h2 := (w936728 D).trans w348618
    have h3 := (w936728 _).trans (w177862 w692435 (Matrix.of mm) (B := (W + cs) * J)
        (by positivity)
      fun b j => w804688 b j)
    have h4 : (m.factorial : ℝ) ≤ m.factorial * J := le_mul_of_one_le_right (by positivity) hJ1
    have h5 := mul_le_mul_of_nonneg_right w156710 w632629.le
    have w911673 : ((k : ℝ) + G g * (k + 1) + m * (W + cs) + m.factorial) * J =
        k * J + G g * ((k + 1) * J) + m * ((W + cs) * J) + m.factorial * J := by ring
    linarith only [h1, h2, h3, h4, h5, w911673]
  have w351366 : w067547 (G (card (v409706 α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 + k')) F ≤
      ρ' * J :=
    ((w862524 _).2.2 B w886819).trans (hP.w630835.trans (mul_le_mul_of_nonneg_right w052486 w632629.le))
  obtain ⟨p, hp, σ', hunit, hkp, w720652⟩ := w694965 F J x rels (w632513 u) (w001111 a Γ) w796490 w142515
    (M * D * (Matrix.of mm).det) w351366 w455764 w947881 w398007 w646646 w625586
  have w296089 : IsUnit (σ' (D * (Matrix.of mm).det)) :=
      isUnit_of_dvd_unit (map_dvd σ' ⟨M, by ring⟩) hunit
  have w575570 : IsUnit (σ' D) := isUnit_of_dvd_unit (map_dvd σ' (dvd_mul_right D _)) w296089
  have w344452 : IsUnit (σ' M) := isUnit_of_dvd_unit
      (map_dvd σ' ⟨D * (Matrix.of mm).det, by ring⟩) hunit
  have w446167 : eval (σ' ∘ (z ∘ Sum.inl)) (specialize (σ' ∘ c) den) = σ' D :=
    v248566 γ α _ _ σ' c (z ∘ Sum.inl) den
  have w330571 := w921132 p _ n α β (specialize (σ' ∘ c) den) (σ' ∘ (z ∘ Sum.inl)) hn
    (by rw [w446167]; exact w983281 w575570)
  have hK := w225853 p σ' (lt_of_le_of_lt hkk' hkp) w344452 w330571
  have w179417 : (fun q => MvPolynomial.map σ' (rels q)) =
      w101214 (specialize (σ' ∘ c) den)
          (fun l => specialize (σ' ∘ c) (num l)) e E Subtype.val :=
    funext fun q => by
      show MvPolynomial.map σ' (specialize c (w824710 den num e E Subtype.val q)) = _
      rw [w420577, w878584]
  rw [w179417] at w720652
  have w244637 : ∀ l, 0 ≤ w796490 l := by
    rintro (l | l)
    · exact w551961 l
    · exact div_nonneg (w045678 _) w632629.le
  have w770460 : ∀ b i, w796490 (.inr (.inr (.inr (b, i, true)))) ≤ w942729 := fun b i =>
    div_le_div_of_nonneg_right (hmm b i) w632629.le
  have w579418 := hc₀ Γ k' (by omega) p α β σ μ (specialize (σ' ∘ c) den)
      (fun l => specialize (σ' ∘ c) (num l))
    e u Subtype.val w796490 γ' k w942729 w142515 ((bound γ α den g hden).1 _ _) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) w244637 (fun l => (hP.size l).2) w770460 hK le_rfl le_rfl le_rfl
        (fun l => σ' (x l)) w720652
  have w745082 : (Matrix.of fun b j => σ' (x (.inr (.inr (.inr (b, j, true)))))).det =
      σ' (Matrix.of mm).det := by
    rw [RingHom.map_det]
    rfl
  have w436164 : eval (fun l => σ' (x (.inl (.inl l)))) (specialize (σ' ∘ c) den) = σ' D := w446167
  rw [w436164, w745082, ← map_mul] at w579418
  exact w983281 w296089 w579418

end w439130.w906888.w487073.w451509.w593024

end
