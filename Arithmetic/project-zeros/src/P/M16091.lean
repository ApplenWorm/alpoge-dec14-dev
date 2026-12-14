module

public import P.M48366
public import P.M04396
public import P.M08298
public import P.M23067
import P.M59365
import P.M00916
import P.M77798
import P.M50375
import P.M63307
import P.M46527

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def w581646 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : w889322 w (∀ α, ZMod (q α))) :
    w889322 w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
  w145985 θ (w062687 θ Prod.fst (v815277 2 Prod.fst Prod.snd (w607383 θ q' y)))

instance w424414 (s : σ ⊕ σ) : NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def w406929 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : w889322 w (∀ α, ZMod (q α))) :
    w889322 w (∀ s : σ ⊕ σ, ZMod (Sum.elim q q' s)) :=
  v663963 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (w080701.w546029 _)
    (w581646 θ q' y)

private theorem w539195 (θ : ℝ≥0) (y : w889322 w (∀ α, ZMod (q α))) :
    w607383 θ q' y = w062687 θ Prod.snd (v663963 (fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => w961946 a.1 a.2)
      (w182047.w028835 q') y) := rfl

theorem w623087.w581646 (θ : ℝ≥0) {y y' : w889322 w (∀ α, ZMod (q α))} {e : ℝ} (h : w623087 y y' e) :
    w623087 (w648824.w581646 θ q' y) (w648824.w581646 θ q' y') e := by
  have h1 : w623087 (w607383 θ q' y) (w607383 θ q' y') e := by
    rw [w539195, w539195]
    exact w623087.w062687 θ Prod.snd (w623087.v663963 _ h)
  exact w623087.w145985 θ (w623087.w062687 θ Prod.fst (w623087.v815277 2 Prod.fst Prod.snd h1))

theorem w966452 {S S₁ δ : ℝ} (hr : w142918 S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) {s : ℝ} (hs : 1 ≤ s)
    (hs₁ : s ≤ S₁) (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s ^ 2) {y : w889322 w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 200 * (θ + 2) * s * (1 + Real.log (s / δ)) + 20 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : v542217 y R D o) :
    v542217 (w581646 θ q' y) (R + 200 * (θ + 2) * s * (1 + Real.log (s / δ)) + 20)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + (20 + 4 * θ) * δ) := by
  have hro : w182047.w111917 S S₁ δ := ⟨hr.w890057, hr.w252365,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.w890057]) (by linarith [hr.w890057])) hr.w458423, hr.w922889, hr.w644784⟩
  intro V hV
  obtain ⟨h1, w017203, hS, w522544, hinv, w239942, -⟩ := hro.v487102
  have hδ := hr.w458423
  have hδ1 := hr.w922889
  have w463900 := hro.w115411
  have h4 := hro.w353342
  have hS₁ := hr.w890057
  have w800729 := w723595 (w182047.w028835 (q := q) q') V hV
  have hV1 : w369767 fun o => (V o).1 := w723595 w668252 V hV
  have hV2 : w369767 fun o => (V o).2 := w723595 w650351 V hV
  have w094685 := w182047.w349826 q
  have w651868 := w182047.w349826 q'
  have hlq : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) =
      Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) := Real.log_mul (by positivity) (by positivity)
  have w591485 : 0 ≤ Real.log (∏ α, (q α : ℝ)) := Real.log_nonneg w094685
  have w437485 : 0 ≤ Real.log (∏ α, (q' α : ℝ)) := Real.log_nonneg w651868
  have w081952 : Loc fun o => (V o).1 := hV.1.comp Prod.fst
  have hZ2 : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have w674471 : H (fun o => (V o).1) ≤ s ^ 2 := by
    rw [w369767.H hV1, w182047.w614575]
    linarith
  have w107961 : H (fun o => (V o).2) ≤ s ^ 2 := by
    rw [w369767.H hV2, w182047.w614575]
    linarith
  have w760078 : Real.log (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) ≤ s ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, w182047.w614575, w182047.w614575]
    exact hH
  have w355694 : 0 ≤ Real.log (s / δ) := Real.log_nonneg (by rw [le_div_iff₀ w522544]; linarith)
  have w965683 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have w956896 : 0 ≤ (θ : ℝ) * s := mul_nonneg w965683 (by linarith)
  have w225841 : 0 ≤ (θ : ℝ) * s * Real.log (s / δ) := mul_nonneg w956896 w355694
  have w644470 : 0 ≤ s * Real.log (s / δ) := mul_nonneg (by linarith) w355694
  have w801081 : 0 ≤ (θ : ℝ) * δ := mul_nonneg w965683 w522544.le
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hη : 1 / (8 * S₁) ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hδ
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have w387727 : δ / 8 ≤ 1 := by linarith
  have w982261 : 1 / S ≤ δ / 8 := le_trans (one_div_le_one_div_of_le (by positivity) w017203) hη
  have w911673 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have w109726 : ((2 : ℝ≥0) : ℝ) ≤ S₁ := by rw [h2]; linarith
  have hA1 := w182047.w478178 hro (h _ w800729) hR (by linarith) θ hθ hZ2 hs hs₁ w107961 w982261 w387727
  have hA2 := w182047.w478178 hro hA1 (by linarith) (by linarith) 2 w109726 w081952 hs hs₁ w674471 w982261 w387727
  rw [h2] at hA2
  have w427030 := w182047.w478178 hro hA2 (by linarith) (by linarith) 2 w109726 hZ2 hs hs₁ w107961 w982261 w387727
  rw [h2] at w427030
  have hfix := (w062687 2 Prod.snd (w062687 2 Prod.fst (w607383 θ q' y))).fix V hV
  have w848249 := w182047.w081097 hro hη w387727 hV hfix 2 w109726 hs hs₁ w760078 w427030 (by rw [h2]; linarith) (by linarith)
  rw [h2] at w848249
  have w133273 := w182047.w478178 hro w848249 (by linarith) (by linarith) θ hθ w081952 hs hs₁ w674471 w982261 w387727
  have w473955 := (w062687 θ Prod.fst (v815277 2 Prod.fst Prod.snd (w607383 θ q' y))).fix V hV
  have w988088 := w182047.w081097 hro hη w387727 hV w473955 θ hθ hs hs₁ w760078 w133273 (by linarith) (by linarith)
  exact w178017.v090508.mono _ w988088 (by linarith) (by linarith) (by linarith)

theorem w471327 {θ : ℝ≥0} (hθ : θ ≤ 1) {y : w889322 w (∀ α, ZMod (q α))} {S Λ e : ℝ} (h : v974137 y S Λ e)
    (hq : ∑ α, Real.log (q α) ≤ S) (hq' : ∑ α, Real.log (q' α) ≤ S) :
    v974137 (w581646 θ q' y) S (Λ + 20) e := by
  have w713276 : ∀ (r : σ → ℕ) [∀ α, NeZero (r α)], ∀ α ∈ Finset.univ, ((r α : ℕ) : ℝ) ≠ 0 :=
    fun r _ α _ => Nat.cast_ne_zero.2 (NeZero.ne (r α))
  have hc : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ S := by
    rw [w182047.w614575, Real.log_prod (w713276 q)]
    exact hq
  have hc' : Real.log (Fintype.card (∀ α, ZMod (q' α))) ≤ S := by
    rw [w182047.w614575, Real.log_prod (w713276 q')]
    exact hq'
  have h1 : v974137 (w607383 θ q' y) S (Λ + 2 * θ) e := by
    rw [w539195]
    exact w498021 θ Prod.snd hc' (w892367 _ h)
  have h2 : v974137 (v815277 2 Prod.fst Prod.snd (w607383 θ q' y)) S (Λ + 2 * θ + 2 * (2 : ℝ≥0) + 2 * (2 : ℝ≥0)) e :=
    w712419 2 (w498021 2 Prod.snd hc' (w498021 2 Prod.fst hc h1))
  have h3 := w712419 θ (w498021 θ Prod.fst hc h2)
  refine w132258 h3 ?_ le_rfl
  have w663229 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  push_cast
  linarith

theorem w259314 : ∀ {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, (sc.T)⁻¹ ≤ θ → θ ≤ 1 → w841544 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ζ : ∀ α, w551197 w sc (q α) (a α)) (w872185 : ∀ α, w551197 w sc (q α) fun m μ => min (a α m μ) θ)
      (w791017 : ∀ α, w551197 w sc (q' α) fun m μ => a α m μ - θ)
      (w595952 : ∀ α, w551197 w sc (q α) fun m μ => a α m μ - θ),
    (∀ α, w464626 (ζ α)) → (∀ α, w464626 (w872185 α)) → (∀ α, w464626 (w791017 α)) → (∀ α, w464626 (w595952 α)) →
    ∀ (w704485 : ∀ α, w551197 w sc (q α) ((1 / 2 : ℝ≥0) • a α))
      (w262807 : ∀ α, w551197 w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ)))
      (w772550 : ∀ α, w551197 w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ))),
    (∀ α, w464626 (w704485 α)) → (∀ α, w464626 (w262807 α)) → (∀ α, w464626 (w772550 α)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ α, Nonempty (w.w514595 sc (Q α) (a α)) ∧ Nonempty (w.w514595 sc (Q α) fun m μ => min (a α m μ) θ) ∧
      Nonempty (w.w514595 sc (Q α) fun m μ => a α m μ - θ)) →
    (∀ α, Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • a α)) ∧
      Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ))) ∧
      Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ)))) →
    ∀ (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)], (∀ α, (Q α : ℝ) * sc.T ^ 10 ≤ Q₂ α) →
    (∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ)) → (∀ α, Nonempty (w.w514595 sc (Q₂ α) fun m μ => min (a α m μ) θ)) →
    w623087 (w581646 θ q' (w889322.v361912 fun α => (ζ α).tow889322))
      (w889322.box (w889322.v361912 fun α => (w872185 α).tow889322) (w889322.v361912 fun α => (w791017 α).tow889322))
      (w729643 sc * √(Fintype.card σ)) := by
  intro w sc σ _ _ q q' Q _ _ _ a θ w965683 w663229 hT hσ ζ w872185 w791017 w595952 hζ w124710 w446229 w681382 w704485 w262807 w772550 w400598 w765011 w809160 hq hQ
    w869645 w513829 w400296 Q₂ _ hQ₂ w435889 w675204
  have w404670 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have he0 : (0 : ℝ) ≤ v670591 sc 3 := Real.rpow_nonneg w404670 _
  have key := w450190.w626645 (w := w) θ (F := fun α => (ζ α).tow889322) (G := fun α => (w872185 α).tow889322)
    (H := fun α => (w791017 α).tow889322) (e := fun _ => v670591 sc 3) (fun _ => he0)
    (fun α _ _ w437781 => w450190.w875487 w965683 w663229 hT (hQ α) (w869645 α) (hq α) (w513829 α).1.some (w513829 α).2.1.some
      (w513829 α).2.2.some (w400296 α).1.some (w400296 α).2.1.some (w400296 α).2.2.some (hQ₂ α) (w435889 α) (w675204 α).some
      (hζ α) (w124710 α) (w446229 α) (w681382 α) (w400598 α) (w765011 α) (w809160 α) w437781)
  have hsq : √(∑ _α : σ, v670591 sc 3 ^ 2) = w729643 sc * √(Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq he0, w729643, mul_comm]
  rw [← hsq]
  exact key

theorem w175054 {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0} (hT : w841544 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hθ : θ ≤ 1) (w965683 : (sc.T)⁻¹ ≤ θ) (hp : ∀ α m μ, p α m μ ≤ 1) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (w908310 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (y : w889322 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.w514595 sc (Q α) (p α)) ∧
        Nonempty (w.w514595 sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.w514595 sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (hcell : ∀ α, ∃ ζ : w551197 w sc (q' α) (fun m μ => p α m μ - θ), w464626 ζ)
    (h : w974681 sc p y lo U δ) :
    w974681 sc (Sum.elim (fun α m μ => min (p α m μ) θ) fun α m μ => p α m μ - θ) (w406929 θ q' y) lo
      (U - 10 * Real.log sc.T) (δ + v670591 sc 4) := by
  exact w857424.w923481 hT hσ hU hθ w965683 hq w908310 y hex h

end w920300.w648824
