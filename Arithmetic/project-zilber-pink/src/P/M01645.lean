module
public import P.M58996
import P.M52599
import P.M49789
import P.M25480
import P.M30734
import P.M70446
import P.M44795
import P.M52070

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : w131897 → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → ℕ → ℝ → ℝ≥0} {F : w131897 → σ → ZMod (p ^ n)}

private theorem w393001 (hF : w369767 F) : ∃ ℒ : Set W.M.F, w062227 ℒ ∧
    (∀ α x, Cone (S.w083519 n (fun ω => F ω α)) x → x ∈ ℒ) ∧ (∀ x ∈ ℒ, w521195 x ∧ v050344 F x) ∧
    ∀ α α' x x', α ≠ α' → Cone (S.w083519 n (fun ω => F ω α)) x → Cone (S.w083519 n (fun ω => F ω α')) x' →
      w530770 x x' = 0 :=
  S.w500293 (E := fun α ω => F ω α) hF

omit [W.IsDense] in
private theorem w750216 (hF : w369767 F) (α : σ) : w369767 fun ω => F ω α :=
  ((w834876 (E := fun α ω => F ω α)).1 hF).1 α

omit [W.IsDense] in
private theorem w899100 (x y : W.M.F) : dist x y ^ 2 = w530770 x x + w530770 y y - 2 * w530770 x y := by
  simp only [w530770, dist_self]
  ring

private def w005858 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) where
  toFun q := Sum.elim (q.1 + q.2) q.2
  invFun f := (fun α => f (Sum.inl α) - f (Sum.inr α), fun α => f (Sum.inr α))
  left_inv q := by ext <;> simp
  right_inv f := by ext (_ | _) <;> simp

private def w116729 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) :=
  (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm

private theorem w610781 {E E' : w131897 → σ → ZMod (p ^ n)} (h : w369767 (v908891 E E')) (α : σ) :
    w369767 (v908891 (fun ω => E ω α) fun ω => E' ω α) :=
  h.comp (w904530 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

private theorem w610956 (hF : w369767 F) {α γ : σ} (hαγ : α ≠ γ) :
    w369767 (v908891 (fun ω => F ω α) fun ω => F ω γ) :=
  hF.comp (w904530 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) γ)) fun q =>
      ⟨Function.update (fun _ => q.2) α q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hαγ.symm])⟩)

private def w320320 {α γ : σ} (hαγ : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (c : ZMod (p ^ n)) :
    (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) where
  toFun x := Function.update x α (β * x α + c * x γ)
  invFun x := Function.update x α ((β⁻¹ : (ZMod (p ^ n))ˣ) * (x α - c * x γ))
  left_inv x := by
    funext j
    rcases eq_or_ne j α with rfl | hj
    · simp [Function.update_of_ne hαγ.symm]
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    rcases eq_or_ne j α with rfl | hj
    · simp [Function.update_of_ne hαγ.symm]
    · simp [Function.update_of_ne hj]

omit [W.IsDense] in
private theorem w206583 (x : W.M.F) : w530770 x x = w225675 x ^ 2 := by
  simp only [w530770, dist_self]
  ring

private theorem w955577 : (w099946 p).real Set.univ = Real.log p := by
  have h1 : (w099946 p).real Set.univ = ((w099946 p).map Real.log).real Set.univ := by
    rw [measureReal_def, measureReal_def, Measure.map_apply Real.measurable_log MeasurableSet.univ,
      Set.preimage_univ]
  have w463900 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [h1, w910652.w134305, measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ico, zero_add, sub_zero, ENNReal.toReal_ofReal w463900]

theorem w339247 (hA : ∀ α, w849085 n (A α)) : w762319 (v896483 S n A) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · simp only [v896483, w093033]
    exact w660159 fun α _ => (w005909 S (hA α)).eqv g _ (w750216 hE α)
  · obtain ⟨ℒ, w900957, hmem, hN, -⟩ := w393001 S hE
    exact (hN _ (w900957.w298875 fun α _ => hmem α _ (w616143 S (hA α)))).1

theorem w320221 (hA : ∀ α, w849085 n (A α)) (hF : w369767 F) : v050344 F (v896483 S n A F) := by
  obtain ⟨ℒ, w900957, hmem, hN, -⟩ := w393001 S hF
  exact (hN _ (w900957.w298875 fun α _ => hmem α _ (w616143 S (hA α)))).2

theorem w422331 (hA : ∀ α, w849085 n (A α)) (hB : ∀ α, w849085 n (B α)) (hF : w369767 F) :
    v896483 S n (A + B) F = v896483 S n A F ⊞₂ v896483 S n B F := by
  obtain ⟨ℒ, w900957, hmem, -, -⟩ := w393001 S hF
  refine Eq.trans ?_ (w900957.w761187 (fun α _ => hmem α _ (w616143 S (hA α))) fun α _ => hmem α _ (w616143 S (hB α)))
  exact w660159 fun α _ => w890105 S (hA α) (hB α) (w750216 hF α)

theorem w273869 (hA : ∀ α, w849085 n (A α)) (t : ℝ≥0) (hF : w369767 F) :
    v896483 S n (t • A) F = t • v896483 S n A F := by
  simp only [v896483, w024786]
  exact w660159 fun α _ => w524991 S (hA α) t (w750216 hF α)

theorem w241033 (hA : ∀ α, w849085 n (A α)) (hB : ∀ α, w849085 n (B α)) (hF : w369767 F) :
    w530770 (v896483 S n A F) (v896483 S n B F) = ∑ α, v376252 p n (A α) (B α) := by
  obtain ⟨ℒ, w900957, hmem, -, w118788⟩ := w393001 S hF
  simp only [v896483]
  rw [w900957.w456797 (fun α _ => hmem α _ (w616143 S (hA α))) fun α _ => hmem α _ (w616143 S (hB α))]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single α (fun β _ hβ => w118788 α β _ _ (Ne.symm hβ) (w616143 S (hA α)) (w616143 S (hB β)))
    (by simp)]
  exact w789026 S (hA α) (hB α) (w750216 hF α)

theorem w908778 (hA : ∀ α, w849085 n (A α)) (hB : ∀ α, w849085 n (B α)) (hF : w369767 F) :
    dist (v896483 S n A F) (v896483 S n B F) ^ 2 = ∑ α, w521941 p n (A α) (B α) := by
  rw [w899100, w241033 S hA hA hF, w241033 S hB hB hF, w241033 S hA hB hF, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hα := w750216 hF α
  rw [← w589569 S (hA α) (hB α) hα, w899100, w789026 S (hA α) (hA α) hα, w789026 S (hB α) (hB α) hα,
    w789026 S (hA α) (hB α) hα]

theorem w333059 {τ : Type} [Fintype τ] [DecidableEq τ] {A : σ ⊕ τ → ℕ → ℝ → ℝ≥0}
    {F : w131897 → σ ⊕ τ → ZMod (p ^ n)} (hA : ∀ α, w849085 n (A α)) (hF : w369767 F) :
    v896483 S n A F = v896483 S n (fun α => A (Sum.inl α)) (fun ω α => F ω (Sum.inl α)) ⊞₂
      v896483 S n (fun α => A (Sum.inr α)) (fun ω α => F ω (Sum.inr α)) := by
  obtain ⟨ℒ, w900957, hmem, -, -⟩ := w393001 S hF
  have hu : ∀ α, w255659 S n (A α) (fun ω => F ω α) ∈ ℒ := fun α => hmem α _ (w616143 S (hA α))
  have huniv : (Finset.univ : Finset (σ ⊕ τ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  simp only [v896483]
  rw [huniv, w900957.w300962 (Finset.disjoint_map_inl_map_inr _ _) (fun i _ => hu i),
    w900957.w200271 _ (fun i _ => hu _), w900957.w200271 _ (fun i _ => hu _)]
  rfl

theorem w682671 (hA : ∀ α, w849085 n (A α)) {α γ : σ} (hαγ : α ≠ γ) (i : Fin 2)
    (h : ∀ m, ∀ μ ∈ v383305 p, A α (m + i) μ ≤ A γ m μ) (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (hF : w369767 F) :
    v896483 S n A (fun ω => Function.update (F ω) α (β * F ω α + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * F ω γ)) =
      v896483 S n A F := by
  set c : ZMod (p ^ n) := (p : ZMod (p ^ n)) ^ (i : ℕ) * χ with hc
  have hF' : w369767 fun ω => w320320 hαγ β c (F ω) := hF.comp (w546029 _)
  obtain ⟨ℒ, w900957, hmem, -, -⟩ := w393001 S hF
  obtain ⟨ℒ', w312156, w455385, -, -⟩ := w393001 S hF'
  have hγ' : (fun ω => w320320 hαγ β c (F ω) γ) = fun ω => F ω γ :=
    funext fun ω => Function.update_of_ne hαγ.symm _ _
  have hα' : (fun ω => w320320 hαγ β c (F ω) α) = fun ω => (β : ZMod (p ^ n)) * F ω α + c * F ω γ :=
    funext fun ω => Function.update_self _ _ _
  show w381257 Finset.univ (fun j => w255659 S n (A j) fun ω => w320320 hαγ β c (F ω) j) =
    w381257 Finset.univ fun j => w255659 S n (A j) fun ω => F ω j
  rw [w312156.w540025 hαγ (fun j => w455385 j _ (w616143 S (hA j))), w900957.w540025 hαγ (fun j => hmem j _ (w616143 S (hA j)))]
  congr 1
  · rw [hα', hγ']
    exact w356145 S (hA α) (hA γ) i h β χ (w610956 hF hαγ)
  · exact w660159 fun j hj => by
      rw [show (fun ω => w320320 hαγ β c (F ω) j) = fun ω => F ω j from
        funext fun ω => Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) _ _]

theorem w086902 (hA : ∀ α, w849085 n (A α)) (hB : ∀ α, w849085 n (B α))
    (h : ∀ α i, ∀ μ ∈ v383305 p, A α i μ ≤ B α i μ) : Le (v896483 S n A) (v896483 S n B) := by
  intro E E' w004449
  obtain ⟨ℒ, w900957, hmem, -, -⟩ := w393001 S (F := fun ω => w005858 (E ω, E' ω))
    (w004449.comp (w546029 w005858))
  obtain ⟨ℒ', w312156, w455385, -, -⟩ := w393001 S (F := fun ω => w116729 (E ω, E' ω))
    (w004449.comp (w546029 w116729))
  refine (w900957.w761187 (s := Finset.univ) (u := fun α => w255659 S n (A α) fun ω => E ω α + E' ω α)
    (v := fun α => w255659 S n (B α) fun ω => E' ω α) (fun α _ => hmem (Sum.inl α) _ (w616143 S (hA α)))
    (fun α _ => hmem (Sum.inr α) _ (w616143 S (hB α)))).symm.trans (Eq.trans ?_ (w312156.w761187
    (u := fun α => w255659 S n (A α) fun ω => E ω α) (v := fun α => w255659 S n (B α) fun ω => E' ω α)
    (fun α _ => w455385 (Sum.inl α) _ (w616143 S (hA α))) (fun α _ => w455385 (Sum.inr α) _ (w616143 S (hB α)))))
  exact w660159 fun α _ => w299219 S (hA α) (hB α) (h α) _ _ (w610781 w004449 α)

theorem w717079 (hA : ∀ α, w849085 n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ v383305 p, A α 0 μ ≤ ϱ) :
    Le (v896483 S n A) fun F => ϱ • w851296 W F := by
  intro E E' w004449
  have w745764 : w369767 E' := by
    have := w004449.comp (w904530 (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
      fun x => ⟨(0, x), rfl⟩)
    exact this
  have w707145 : w851296 W E' = w381257 Finset.univ fun α => w851296 W fun ω => E' ω α :=
    w845605 (e := fun α ω => E' ω α) w745764 Finset.univ fun ω ω' => by simp [funext_iff]
  obtain ⟨ℒ, w900957, hmem, -, -⟩ := w393001 S (F := fun ω => w005858 (E ω, E' ω))
    (w004449.comp (w546029 w005858))
  obtain ⟨ℒ', w312156, w455385, -, -⟩ := w393001 S (F := fun ω => w116729 (E ω, E' ω))
    (w004449.comp (w546029 w116729))
  show v896483 S n A (fun ω => E ω + E' ω) ⊞₂ ϱ • w851296 W E' = v896483 S n A E ⊞₂ ϱ • w851296 W E'
  rw [w707145, w024786]
  refine (w900957.w761187 (s := Finset.univ) (u := fun α => w255659 S n (A α) fun ω => E ω α + E' ω α)
    (v := fun α => ϱ • w851296 W fun ω => E' ω α) (fun α _ => hmem (Sum.inl α) _ (w616143 S (hA α)))
    (fun α _ => w900957.smul ϱ _ (hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))))).symm.trans
    (Eq.trans ?_ (w312156.w761187 (u := fun α => w255659 S n (A α) fun ω => E ω α)
    (v := fun α => ϱ • w851296 W fun ω => E' ω α) (fun α _ => w455385 (Sum.inl α) _ (w616143 S (hA α)))
    (fun α _ => w312156.smul ϱ _ (w455385 (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))))))
  exact w660159 fun α _ => w230951 S (hA α) (h α) _ _ (w610781 w004449 α)

theorem w979182 (hA : ∀ α, w849085 n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ v383305 p, A α 0 μ ≤ ϱ)
    {F₁ F₂ : w131897 → σ → ZMod (p ^ n)} (h₁ : w369767 F₁) (h₂ : w369767 F₂) :
    dist (v896483 S n A F₁) (v896483 S n A F₂) ≤ 4 * ϱ * √(H fun ω => F₁ ω - F₂ ω) := by
  simpa using v974137 (w339247 S hA).eqv (v171196.1 (w717079 S hA h)) h₁ h₂

theorem w555798 (hA : ∀ α, w849085 n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ v383305 p, A α 0 μ ≤ ϱ) (hF : w369767 F) :
    w225675 (v896483 S n A F) ≤ ϱ * √(Fintype.card σ * n * Real.log p) := by
  have hL := w955577 (p := p)
  have w463900 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hb : ∀ α i μ, (w883580.v036057 p (A α i) μ : ℝ) ≤ ϱ := by
    intro α i μ
    have hanti : Antitone fun m => A α m μ := antitone_nat_of_succ_le fun m => (hA α).2.2.1 m μ
    by_cases hμ : μ ∈ v383305 p
    · simp only [w883580.v036057, Set.indicator, hμ, if_true]
      exact NNReal.coe_le_coe.2 ((hanti (Nat.zero_le i)).trans (h α μ hμ))
    · simp [w883580.v036057, Set.indicator, hμ]
  have hg : ∀ α, v376252 p n (A α) (A α) ≤ n * ((ϱ : ℝ) ^ 2 * Real.log p) := by
    intro α
    have hi : ∀ i, w025060 p (w883580.v036057 p (A α i)) (w883580.v036057 p (A α i)) ≤ (ϱ : ℝ) ^ 2 * Real.log p := by
      intro i
      have hc : ∫ _μ, ((ϱ : ℝ) ^ 2) ∂w099946 p = (ϱ : ℝ) ^ 2 * Real.log p := by
        simp only [integral_const, smul_eq_mul, ← measureReal_def, hL]
        ring
      rw [← hc]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
        (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
      have := hb α i μ
      have h0 := NNReal.coe_nonneg (w883580.v036057 p (A α i) μ)
      dsimp only
      nlinarith
    calc v376252 p n (A α) (A α) ≤ ∑ _i ∈ Finset.range n, (ϱ : ℝ) ^ 2 * Real.log p :=
          Finset.sum_le_sum fun i _ => hi i
      _ = n * ((ϱ : ℝ) ^ 2 * Real.log p) := by simp
  have hpos : 0 ≤ (Fintype.card σ : ℝ) * n * Real.log p := by positivity
  have hsq : w225675 (v896483 S n A F) ^ 2 ≤ ((ϱ : ℝ) * √(Fintype.card σ * n * Real.log p)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpos, ← w206583, w241033 S hA hA hF]
    calc ∑ α, v376252 p n (A α) (A α) ≤ ∑ _α : σ, n * ((ϱ : ℝ) ^ 2 * Real.log p) :=
          Finset.sum_le_sum fun α _ => hg α
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  calc w225675 (v896483 S n A F) = √(w225675 (v896483 S n A F) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(((ϱ : ℝ) * √(Fintype.card σ * n * Real.log p)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_sq (by positivity)

end w883580.Cone
