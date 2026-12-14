module

public import P.M94873

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466

theorem w895519 {K : Type} [Field K] {W : w058570 K} [W.IsDense] {σ : Type} [Fintype σ] {Γ : σ → Type}
    {Z : ∀ α, w131897 → Γ α} (h : w380137 Z) {𝒦 : σ → Set W.M.F} (flat : ∀ α, w062227 (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, w521195 x ∧ v050344 (Z α) x) : ∃ ℒ : Set W.M.F, w062227 ℒ ∧ (∀ α, 𝒦 α ⊆ ℒ) ∧
      (∀ x ∈ ℒ, w521195 x ∧ v050344 (fun ω α => Z α ω) x) ∧ ∀ x x' : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) → (∀ α, x' α ∈ 𝒦 α) →
        w530770 (w381257 Finset.univ x) (w381257 Finset.univ x') = ∑ α, w530770 (x α) (x' α) := by
  classical
  obtain ⟨Z', -, ind⟩ := w264918 Unit (Loc.v361912 h.1)
  have prod := fun {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) =>
    w890687 h ind.symm (fun α => (flat α).w734597) hN hx hx' (w140289 Z').1.zero (w140289 Z').1.zero
  simp only [w360789, w468558, add_zero] at prod
  refine ⟨{y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = w381257 Finset.univ x}, ⟨?_, ?_, ?_, ?_⟩, fun α x hx => ?_, ?_,
    fun x x' hx hx' => (prod hx hx').2.2.1⟩
  · exact ⟨fun _ => 0, fun α => (flat α).zero, (w728385 fun _ _ => rfl).symm⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (flat α).smul c _ (hx α), w024786 c _ x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (flat α).box _ (hx α) _ (hx' α), (prod hx hx').2.2.2⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ _ ⟨z, hz, rfl⟩
    rw [(prod hx hx').2.2.2, (prod hz fun α => (flat α).box _ (hx α) _ (hx' α)).2.2.1, (prod hz hx).2.2.1,
      (prod hz hx').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (flat α).add _ (hx α) _ (hx' α) _ (hz α)
  · refine ⟨fun β => if β = α then x else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs with e
      exacts [e ▸ hx, (flat β).zero]
    · rw [(flat α).w191323 (Finset.mem_univ α) (by simpa using hx) fun β _ e => ite_eq_right e, ite_eq_left rfl]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(prod hx hx).1, (w140289 _).1.w381257 fun α _ => (hN α _ (hx α)).2.mono fun _ _ e => congrFun e α⟩

namespace w695525
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
  (T : ∀ l : Λ, v501792 D n η l) {σ : Type} [Fintype σ]

def v248192 (E : σ → w131897 → ZMod (p ^ n)) (a : σ × Λ × Fin n → ℝ≥0) : W.M.F :=
  w381257 Finset.univ fun α => w691392 T (fun q => a (α, q)) (E α)

theorem w225711 (E : w131897 → ZMod (p ^ n)) (a : Unit × Λ × Fin n → ℝ≥0) :
    v248192 T (fun _ : Unit => E) a = w691392 T (fun q => a ((), q)) E := by
  rw [v248192, Finset.univ_unique, w068635]

variable [DecidableEq σ] [W.IsDense] (h : w733118 p η Λ) {E : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω)
include h hE

theorem w287666 : ∃ ℒ : Set W.M.F, w062227 ℒ ∧ (∀ α a, w691392 T a (E α) ∈ ℒ) ∧
    (∀ x ∈ ℒ, w521195 x ∧ v050344 (fun ω α => E α ω) x) ∧
    ∀ a b, w530770 (v248192 T E a) (v248192 T E b) = ∑ α, w530770 (w691392 T (fun q => a (α, q)) (E α))
      (w691392 T (fun q => b (α, q)) (E α)) := by
  obtain ⟨w405995, ind⟩ := w834876.1 hE
  obtain ⟨ℒ, flat, sub, hN, prod⟩ :=
    w895519 ind (fun α => w031901 T (w405995 α) h) fun α x hx => w768998 (w405995 α) h hx
  exact ⟨ℒ, flat, fun α a => sub α (w005155 T _ a), hN, fun a b =>
    prod _ _ (fun α => w005155 T _ _) fun α => w005155 T _ _⟩

theorem w422331 (a b : σ × Λ × Fin n → ℝ≥0) : v248192 T E (a + b) = v248192 T E a ⊞₂ v248192 T E b := by
  obtain ⟨ℒ, flat, mem, -⟩ := w287666 T h hE
  rw [v248192, v248192, v248192, ← flat.w761187 (fun α _ => mem α _) fun α _ => mem α _]
  exact w660159 fun α _ => w952185 T ((w834876.1 hE).1 α) h _ _

theorem w482978 (a b : σ × Λ × Fin n → ℝ≥0) : w530770 (v248192 T E a) (v248192 T E b) =
    ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * v489123 η := by
  obtain ⟨ℒ, -, -, -, prod⟩ := w287666 T h hE
  rw [prod]
  exact Finset.sum_congr rfl fun α _ => w830504 T ((w834876.1 hE).1 α) h _ _

theorem w517952 {τ : Type} [Fintype τ] (i : τ ↪ σ) {a : σ × Λ × Fin n → ℝ≥0}
    (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) : v248192 T E a = v248192 T (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, flat, mem, -⟩ := w287666 T h hE
  exact flat.w909269 i (fun α => mem α _) fun α hα => by
    rw [show (fun q => a (α, q)) = 0 from funext fun q => ha (α, q) hα, w551830]

theorem w654121 (a : σ × Λ × Fin n → ℝ≥0) : w521195 (v248192 T E a) ∧ v050344 (fun ω α => E α ω) (v248192 T E a) :=
  let ⟨_, flat, mem, hN, _⟩ := w287666 T h hE
  hN _ (flat.w298875 fun α _ => mem α _)

theorem w218675 {α γ : σ} (e : α ≠ γ) (a : σ × Λ × Fin n → ℝ≥0) : v248192 T E a =
    (w691392 T (fun q => a (α, q)) (E α) ⊞₂ w691392 T (fun q => a (γ, q)) (E γ)) ⊞₂
      w381257 ((Finset.univ.erase α).erase γ) fun δ => w691392 T (fun q => a (δ, q)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := w287666 T h hE
  flat.w540025 e fun δ => mem δ _

omit h [W.IsDense] in
theorem w644385 {α γ : σ} (e : α ≠ γ) : w369767 (v908891 (E α) (E γ)) :=
  hE.comp (w904530 ((Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) α).prod (Pi.evalAddMonoidHom _ γ))
    fun y => ⟨Pi.single α y.1 + Pi.single γ y.2, by simp [e, e.symm]⟩)

omit h [W.IsDense] in
theorem w571633 {α γ : σ} (e : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    w369767 fun ω δ => Function.update E α (fun ω => β * E α ω + κ * E γ ω) δ ω := by
  let f : (σ → ZMod (p ^ n)) →+ σ → ZMod (p ^ n) :=
    { toFun := fun x => Function.update x α (β * x α + κ * x γ)
      map_zero' := by simp
      map_add' := fun x y => funext fun δ => by
        rcases eq_or_ne δ α with rfl | hδ
        · simp only [Function.update_self, Pi.add_apply]; ring
        · simp [hδ] }
  have surj : Function.Surjective f := fun y =>
    ⟨Function.update y α (β⁻¹ * (y α - κ * y γ)), by simp [f, e.symm]⟩
  convert hE.comp (w904530 f surj) using 3 with ω δ
  rcases eq_or_ne δ α with rfl | hδ
  · simp [f]
  · simp [f, hδ]

theorem w682671 (a : σ × Λ × Fin n → ℝ≥0) {α γ : σ} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (i : Fin 2)
    (e : α ≠ γ) (ha : ∀ l m, v440542 (fun q => a (α, q)) l (m + i) ≤ v440542 (fun q => a (γ, q)) l m) :
    v248192 T (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω) a = v248192 T E a := by
  have two := w644385 hE e
  rw [w218675 T h (w571633 hE e β _) e, w218675 T h hE e, Function.update_self, Function.update_of_ne e.symm,
    w870422 T h i χ ha _ _ (by simpa using w440379 two β 0), w500992 T _ β (w250976.1 two).1]
  refine congrArg _ (w660159 fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

theorem w562430 {Δ : Type} {Z : w131897 → Δ} (ind : Indep (fun ω α => E α ω) Z) (a b : σ × Λ × Fin n → ℝ≥0)
    {y y' : W.M.F} (hy : v050344 Z y) (hy' : v050344 Z y') :
    dist (v248192 T E a ⊞₂ y) (v248192 T E b ⊞₂ y') ^ 2 = dist (v248192 T E a) (v248192 T E b) ^ 2 + dist y y' ^ 2 :=
  (w986775 ind (w654121 T h hE a).1 (w654121 T h hE b).1 (w422331 T h hE a b ▸ (w654121 T h hE _).1)
    (w654121 T h hE a).2 (w654121 T h hE b).2 hy hy').1

private theorem w891320 (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : ∃ (Ξ : W.M.F) (γ : σ → ℕ → ℝ → ℝ≥0),
    (∀ α i, w485894 p (γ α i)) ∧ w623087 Ξ (v248192 T E a) (w381257 Finset.univ fun α => w901719 D n (γ α) (E α)) := by
  have w405995 := (w834876.1 hE).1
  cases n with
  | zero =>
    refine ⟨0, 0, fun _ _ => w766684, w259134.2 (w660159 fun α _ => ?_)⟩
    rw [w691392, w901719, Finset.univ_eq_empty, w715694, Finset.range_zero, w715694]
  | succ m =>
    have one : ∀ α, v957874 ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => funext fun ω => by
      simp [v957874, Matrix.one_apply]
    have w174063 : ∀ α i, w020511 i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = w117678 p i ∘ E α := fun α i => by
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by omega)⟩
      have d₀ : w117678 p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [w117678]
      have d₁ : w117678 p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [w117678, ZMod.val_one]
      funext ω
      simp [w020511, v957874, Matrix.one_apply, apply_ite (w117678 p 0), d₀, d₁]
    have w740982 : ∀ α i, w485894 p (∑ q : Λ × Fin (m + 1), if i ≤ (q.2 : ℕ) then a (α, q) • w609296 η q.1 else 0) :=
      fun α i => w093637 fun q _ => by
        split_ifs
        exacts [(w856684 _ _).smul _, w766684]
    have := w667821 hE 1 isUnit_one _ w740982 (fun α => w691392 T (fun q => a (α, q)) (E α))
      (fun α => by rw [one]; exact (w655635 T h _).eqv.v062926 (w405995 α))
      (fun α => by rw [one]; exact w618870 T (w405995 α) h _) hp
    simp only [w174063] at this
    exact ⟨_, _, w740982, this⟩

theorem w533841 (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : w523772 (v248192 T E a) := by
  obtain ⟨Ξ, γ, hγ, w305471⟩ := w891320 T h hE hp a
  have digits := w775807 hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => w117678 p q.2 ∘ E q.1) digits
  have sub := D.w997410 hp (E := fun q : σ × Fin n => w117678 p q.2 ∘ E q.1) digits (fun q => γ q.1 q.2) fun q => hγ _ _
  rw [flat.w010747 fun q => mem _ q (hγ _ _)] at sub
  rw [w660159 (u := fun α => w901719 D n (γ α) (E α)) fun α _ =>
    flat.w952641 fun i hi => mem _ (α, ⟨i, hi⟩) (hγ α i)] at w305471
  rwa [w523772, w305471.v008408.1, w305471.v008408.2.1]

end w695525
end w357961.w080701
