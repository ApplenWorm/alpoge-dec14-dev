module

public import P.M18918

namespace w357961.w534253.w357961.w080701.Loc
export _root_.w357961.w080701.Loc (v361912)
end w357961.w534253.w357961.w080701.Loc
namespace w357961.w534253.w357961.w080701.w623087
export _root_.w357961.w080701.w623087 (v419109)
end w357961.w534253.w357961.w080701.w623087
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466

theorem w895519 {K : Type} [Field K] {W : w058570 K} [W.IsDense] {σ : Type} [Fintype σ]
    {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} (h : w380137 Z) {𝒦 : σ → Set W.M.F}
    (flat : ∀ α, w062227 (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, w521195 x ∧ v050344 (Z α) x) :
    ∃ ℒ : Set W.M.F, w062227 ℒ ∧ (∀ α, 𝒦 α ⊆ ℒ) ∧
      (∀ x ∈ ℒ, w521195 x ∧ v050344 (fun ω α => Z α ω) x) ∧
      ∀ x x' : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) → (∀ α, x' α ∈ 𝒦 α) →
        w530770 (w381257 Finset.univ x) (w381257 Finset.univ x') = ∑ α, w530770 (x α) (x' α) := by
  classical
  obtain ⟨Z', -, ind⟩ := w264918 Unit (Loc.v361912 h.1)
  have z₀ : v050344 Z' (0 : W.M.F) := (w140289 Z').1.zero
  have P := fun {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) =>
    w890687 h ind.symm (fun α => (flat α).w734597) hN hx hx' z₀ z₀
  simp only [w360789, w087532, add_zero] at P
  refine ⟨{y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = w381257 Finset.univ x},
    ⟨⟨fun _ => 0, fun α => (flat α).zero, (w728385 fun _ _ => rfl).symm⟩, ?_, ?_, ?_⟩,
    fun α x hx => ?_, ?_, fun x x' hx hx' => (P hx hx').2.2.1⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (flat α).smul c _ (hx α), w024786 c _ x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (flat α).box _ (hx α) _ (hx' α), (P hx hx').2.2.2⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ _ ⟨z, hz, rfl⟩
    rw [(P hx hx').2.2.2, (P hz fun α => (flat α).box _ (hx α) _ (hx' α)).2.2.1, (P hz hx).2.2.1,
      (P hz hx').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (flat α).add _ (hx α) _ (hx' α) _ (hz α)
  · refine ⟨fun β => if β = α then x else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs with e
      exacts [e ▸ hx, (flat β).zero]
    · exact (((flat α).w191323 (Finset.mem_univ α) (by simpa using hx)
        fun β _ e => if_neg e).trans (if_pos rfl)).symm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(P hx hx).1, (w140289 _).1.w381257 fun α _ => (hN α _ (hx α)).2.mono fun _ _ e =>
      congrFun e α⟩
namespace w695525
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
  (T : ∀ l : Λ, v501792 D n η l) {σ : Type} [Fintype σ]

def v248192 (E : σ → w131897 → ZMod (p ^ n)) (a : σ × Λ × Fin n → ℝ≥0) : W.M.F :=
  w381257 Finset.univ fun α => w691392 T (fun q => a (α, q)) (E α)

theorem w225711 (E : w131897 → ZMod (p ^ n)) (a : Unit × Λ × Fin n → ℝ≥0) :
    v248192 T (fun _ : Unit => E) a = w691392 T (fun q => a ((), q)) E := by
  simp [v248192, w381257, Finset.univ_unique]
variable [DecidableEq σ] [W.IsDense] (h : w733118 p η Λ) {E : σ → w131897 → ZMod (p ^ n)}
  (hE : w369767 fun ω α => E α ω)
include h hE

theorem w287666 : ∃ ℒ : Set W.M.F, w062227 ℒ ∧ (∀ α a, w691392 T a (E α) ∈ ℒ) ∧
    (∀ x ∈ ℒ, w521195 x ∧ v050344 (fun ω α => E α ω) x) ∧
    ∀ a b, w530770 (v248192 T E a) (v248192 T E b) = ∑ α, w530770 (w691392 T (fun q => a (α, q)) (E α))
      (w691392 T (fun q => b (α, q)) (E α)) := by
  have hU := (w834876.1 hE).1
  obtain ⟨ℒ, fl, sub, hN, hip⟩ := w895519 (w834876.1 hE).2
    (fun α => w031901 T (hU α) h) fun α _ hx => w768998 (hU α) h hx
  exact ⟨ℒ, fl, fun α a => sub α (w005155 T (E α) a), hN, fun a b =>
    hip _ _ (fun α => w005155 T (E α) _) fun α => w005155 T (E α) _⟩
theorem w422331 (a b : σ × Λ × Fin n → ℝ≥0) : v248192 T E (a + b) = v248192 T E a ⊞₂ v248192 T E b := by
  obtain ⟨ℒ, fl, mem, -⟩ := w287666 T h hE
  unfold v248192
  rw [← fl.w761187 (fun α _ => mem α _) fun α _ => mem α _]
  exact w660159 fun α _ => w952185 T ((w834876.1 hE).1 α) h _ _
theorem w482978 (a b : σ × Λ × Fin n → ℝ≥0) : w530770 (v248192 T E a) (v248192 T E b) =
    ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * v489123 η := by
  obtain ⟨-, -, -, -, hip⟩ := w287666 T h hE
  rw [hip]
  exact Finset.sum_congr rfl fun α _ => w830504 T ((w834876.1 hE).1 α) h _ _
theorem w517952 {τ : Type} [Fintype τ] (i : τ ↪ σ) {a : σ × Λ × Fin n → ℝ≥0}
    (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    v248192 T E a = v248192 T (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, fl, mem, -⟩ := w287666 T h hE
  refine fl.w909269 i (fun α => mem α _) fun α hα => ?_
  rw [show (fun q => a (α, q)) = 0 from funext fun q => ha (α, q) hα]
  exact w551830 T (E α)
theorem w654121 (a : σ × Λ × Fin n → ℝ≥0) :
    w521195 (v248192 T E a) ∧ v050344 (fun ω α => E α ω) (v248192 T E a) := by
  obtain ⟨ℒ, fl, mem, hN, -⟩ := w287666 T h hE
  exact hN _ (fl.w298875 fun α _ => mem α _)
theorem w218675 {α γ : σ} (e : α ≠ γ) (a : σ × Λ × Fin n → ℝ≥0) : v248192 T E a =
    (w691392 T (fun q => a (α, q)) (E α) ⊞₂ w691392 T (fun q => a (γ, q)) (E γ)) ⊞₂
      w381257 ((Finset.univ.erase α).erase γ) fun δ => w691392 T (fun q => a (δ, q)) (E δ) := by
  obtain ⟨ℒ, fl, mem, -⟩ := w287666 T h hE
  exact fl.w540025 e fun δ => mem δ _
omit h [W.IsDense] in
theorem w644385 {α γ : σ} (e : α ≠ γ) : w369767 (v908891 (E α) (E γ)) :=
  w703576.w644385 hE e
omit h [W.IsDense] in
theorem w571633 {α γ : σ} (e : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    w369767 fun ω δ => Function.update E α (fun ω => β * E α ω + κ * E γ ω) δ ω := by
  let f : (σ → ZMod (p ^ n)) ≃ _ :=
    { toFun := fun c => Function.update c α (β * c α + κ * c γ)
      invFun := fun c => Function.update c α (↑β⁻¹ * (c α - κ * c γ))
      left_inv := fun c => funext fun δ => by
        by_cases hδ : δ = α <;> simp [Function.update_apply, e.symm, hδ]
      right_inv := fun c => funext fun δ => by
        by_cases hδ : δ = α <;> simp [Function.update_apply, e.symm, hδ] }
  convert hE.comp (w546029 f) using 1
  funext ω δ
  by_cases hδ : δ = α <;> simp [f, Function.update_apply, hδ]
theorem w682671 (a : σ × Λ × Fin n → ℝ≥0) {α γ : σ} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (i : Fin 2) (e : α ≠ γ)
    (ha : ∀ l m, v440542 (fun q => a (α, q)) l (m + i) ≤ v440542 (fun q => a (γ, q)) l m) :
    v248192 T (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω) a =
      v248192 T E a := by
  have hp2 : w369767 (v908891 (fun ω => β * E α ω) (E γ)) := by
    simpa using w440379 (w703576.w644385 hE e) β 0
  have sh := w870422 T h i χ ha _ _ hp2
  rw [w500992 T _ β ((w834876.1 hE).1 α)] at sh
  rw [w218675 T h (w571633 hE e β _) e, w218675 T h hE e, Function.update_self,
    Function.update_of_ne e.symm, sh]
  congr 1
  exact w660159 fun δ hδ => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]
theorem w562430 {Δ : Type} {Z : w131897 → Δ} (ind : Indep (fun ω α => E α ω) Z)
    (a b : σ × Λ × Fin n → ℝ≥0) {y y' : W.M.F} (hy : v050344 Z y) (hy' : v050344 Z y') :
    dist (v248192 T E a ⊞₂ y) (v248192 T E b ⊞₂ y') ^ 2 =
      dist (v248192 T E a) (v248192 T E b) ^ 2 + dist y y' ^ 2 := by
  have hU := (w834876.1 hE).1
  have d := fun {y y' : W.M.F} (hy : v050344 Z y) (hy' : v050344 Z y') => (w890687 (w834876.1 hE).2 ind
    (fun α => (w031901 T (hU α) h).w734597) (fun α _ hx => w768998 (hU α) h hx)
    (fun α => w005155 T (E α) fun q => a (α, q)) (fun α => w005155 T (E α) fun q => b (α, q))
    hy hy').2.1
  have d₀ := d (w140289 Z).1.zero (w140289 Z).1.zero
  simp only [w360789, dist_self] at d₀
  unfold v248192
  rw [d hy hy', d₀]
  ring
private theorem w891320 (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (γ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, w485894 p (γ α i)) ∧
      w623087 Ξ (v248192 T E a) (w381257 Finset.univ fun α => w901719 D n (γ α) (E α)) := by
  rcases n with _ | m
  ·
    exact ⟨0, 0, fun _ _ => w766684, by simp [v248192, w691392, w901719, w381257, w623087.v419109]⟩
  have hU := (w834876.1 hE).1
  have hγ : ∀ α i, w485894 p (∑ q : Λ × Fin (m + 1),
      if i ≤ (q.2 : ℕ) then a (α, q) • w609296 η q.1 else 0) := fun α i =>
    w093637 fun q _ => by split_ifs; exacts [(w856684 η q.1).smul _, w766684]
  have one : ∀ α, v957874 ((1 : Matrix σ σ _) α) E = E α := fun α =>
    funext fun ω => by simp [v957874, Matrix.one_apply]
  have digit : ∀ α i, w020511 i ((1 : Matrix σ σ _) α) E = w117678 p i ∘ E α :=
    fun α i => funext fun ω => by
      simp [w020511, v957874, Matrix.one_apply, apply_ite (w117678 p 0 : ZMod (p ^ (m + 1)) → ZMod p),
        w439512.w580187]
  have w305471 := w667821 (D := D) hE 1 isUnit_one _ hγ (fun α => w691392 T (fun q => a (α, q)) (E α))
    (by simpa only [one] using fun α => (w768998 (hU α) h (w005155 T (E α) _)).2)
    (by simpa only [one] using fun α => w618870 T (hU α) h fun q => a (α, q)) hp
  simp only [digit] at w305471
  exact ⟨_, _, hγ, w305471⟩
theorem w533841 (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : w523772 (v248192 T E a) := by
  obtain ⟨Ξ, γ, hγ, hn⟩ := w891320 T h hE hp a
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (w695525.w775807 hE)
  rw [w523772, hn.v008408.1, hn.v008408.2.1]
  simp only [w901719, Function.comp_def]
  rw [w660159 fun α _ =>
    flat.w952641 (w := fun i => D.w173384 (γ α i) fun ω => w117678 p i (E α ω)) fun i hi =>
      mem _ (α, ⟨i, hi⟩) (hγ α i), ← flat.w010747 fun q => mem _ q (hγ q.1 q.2)]
  exact D.w997410 hp (w695525.w775807 hE) (fun q => γ q.1 q.2) fun q => hγ q.1 q.2
end w695525
end w357961.w534253.w357961.w080701
