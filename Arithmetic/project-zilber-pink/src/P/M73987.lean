module
public import P.M43210
public import P.M30952
public import P.M59085
public import P.M92068
public import P.M44795
public import P.M91336
public import P.M52599

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}
variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : w131897 → σ → ZMod (p ^ n)}

omit [W.IsDense] in
theorem w418370 (a : ℕ → ℝ → ℝ≥0) (E : w131897 → ZMod (p ^ n)) :
    w255659 S n a E = w255659 S n (fun m => w883580.v036057 p (a m)) E := by
  have h : ∀ m, w883580.v036057 p (a m - a (m + 1)) = w883580.v036057 p (w883580.v036057 p (a m) - w883580.v036057 p (a (m + 1))) := by
    intro m
    funext μ
    simp only [w883580.v036057, Set.indicator, Pi.sub_apply]
    split_ifs <;> simp
  unfold w255659
  congr 1
  funext m
  rw [h m]

omit [Fact p.Prime] in
private theorem w296766 (f : ℝ → ℝ≥0) : w883580.v036057 p (w883580.v036057 p f) = w883580.v036057 p f := by
  funext μ
  simp only [w883580.v036057, Set.indicator]
  split_ifs <;> rfl

private abbrev w130799 (α γ : σ) : Type := {β : σ // β ≠ α ∧ β ≠ γ}

private theorem w924303 (hA : ∀ β, w849085 n (A β)) {α γ : σ} (hαγ : α ≠ γ) {G : w131897 → σ → ZMod (p ^ n)}
    (hG : w369767 G) :
    v896483 S n A G = (w255659 S n (A α) (fun ω => G ω α) ⊞₂ w255659 S n (A γ) (fun ω => G ω γ)) ⊞₂
      v896483 S n (fun β : w130799 α γ => A β) (fun ω β => G ω β) := by
  obtain ⟨ℒ, w900957, hmem, -, -⟩ := S.w500293 (E := fun β ω => G ω β) hG
  have hu : ∀ β, w255659 S n (A β) (fun ω => G ω β) ∈ ℒ := fun β => hmem β _ (w616143 S (hA β))
  have huniv : (Finset.univ : Finset σ) =
      insert α (insert γ (Finset.univ.map (Function.Embedding.subtype _ : w130799 α γ ↪ σ))) := by
    ext β
    by_cases h1 : β = α
    · simp [h1]
    by_cases h2 : β = γ
    · simp [h2]
    · simp [h1, h2]
  have w237132 : γ ∉ Finset.univ.map (Function.Embedding.subtype _ : w130799 α γ ↪ σ) := by simp
  have hnα : α ∉ insert γ (Finset.univ.map (Function.Embedding.subtype _ : w130799 α γ ↪ σ)) := by
    simp [hαγ]
  simp only [v896483]
  rw [huniv, w665105 w900957 hnα (fun i _ => hu i), w665105 w900957 w237132 (fun i _ => hu i),
    w900957.w200271 _ (fun i _ => hu _), ← w900957.v084743 (hu α) (hu γ) (w900957.w298875 fun i _ => hu _)]
  rfl

omit [W.IsDense] in
private theorem w263571 (hF : w369767 F) {α γ : σ} (hαγ : α ≠ γ) :
    w369767 (v908891 (fun ω (β : w130799 α γ) => F ω β) (v908891 (fun ω => F ω α) (fun ω => F ω γ))) := by
  let f : (σ → ZMod (p ^ n)) →+ (w130799 α γ → ZMod (p ^ n)) × (ZMod (p ^ n) × ZMod (p ^ n)) :=
    { toFun := fun g => (fun β => g β, (g α, g γ)), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hs : Function.Surjective f := by
    rintro ⟨r, x, y⟩
    refine ⟨fun β => if h : β = α then x else if h' : β = γ then y else r ⟨β, h, h'⟩, ?_⟩
    refine Prod.ext (funext fun β => ?_) (Prod.ext ?_ ?_)
    · simp [f, β.2.1, β.2.2]
    · simp [f]
    · simp [f, hαγ.symm]
  exact hF.comp (w904530 f hs)

omit [W.IsDense] in
private theorem w877378 (hF : w369767 F) {α γ : σ} (hαγ : α ≠ γ) (c : ZMod (p ^ n)) :
    w369767 fun ω => Function.update (F ω) α (F ω α + c * F ω γ) := by
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext β
        by_cases h : β = α
        · rw [h]; simp [Function.update_of_ne hαγ.symm]
        · simp [Function.update_of_ne h]
      right_inv := fun g => by
        funext β
        by_cases h : β = α
        · rw [h]; simp [Function.update_of_ne hαγ.symm]
        · simp [Function.update_of_ne h] }
  exact w063112.w523873 hF e

omit [W.IsDense] in
private theorem w822208 {Δ : Type} {Z : w131897 → Δ} (hF : w369767 F) (w512847 : Indep F Z) {α γ : σ} (hαγ : α ≠ γ) :
    Indep (v908891 (fun ω => F ω α) (fun ω => F ω γ)) (v908891 Z (fun ω (β : w130799 α γ) => F ω β)) := by
  have h' := (w250976.1 (w263571 hF hαγ)).2.2
  have h : Indep Z (v908891 (fun ω (β : w130799 α γ) => F ω β) (v908891 (fun ω => F ω α) (fun ω => F ω γ))) :=
    w512847.symm.mono (fun _ _ e => e) (fun ω ω' e => by simp only [v908891, e])
  exact (Indep.v084743 h h').1.symm

private theorem w656589 {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, w849085 n (B β)) (hF : w369767 F) {α γ : σ}
    (hαγ : α ≠ γ) (v : ZMod p) :
    v896483 S n B (fun ω => Function.update (F ω) α
      (w339665 (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω)) =
      w372404 S n (B α) (B γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        v896483 S n (fun β : w130799 α γ => B β) fun ω β => F ω β := by
  have hl : ∀ ω, w339665 (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω =
      F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ := fun ω => rfl
  simp only [hl]
  rw [w924303 S hB hαγ (w877378 hF hαγ ((v.val : ℕ) : ZMod (p ^ n)))]
  simp only [Function.update_self, Function.update_of_ne hαγ.symm]
  have hr : (fun ω (β : w130799 α γ) => Function.update (F ω) α (F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ) β) =
      fun ω (β : w130799 α γ) => F ω β := by
    funext ω β
    exact Function.update_of_ne β.2.1 _ _
  rw [hr]
  rfl

omit [W.IsDense] in
theorem w520222 {α γ : σ} (hαγ : α ≠ γ) (a' c' : ℕ → ℝ → ℝ≥0) (G : w131897 → σ → ZMod (p ^ n)) :
    v896483 S n (Function.update (Function.update A α a') γ c') G =
      v896483 S n (Function.update (Function.update A α (fun m => w883580.v036057 p (a' m))) γ
        (fun m => w883580.v036057 p (c' m))) G := by
  unfold v896483
  congr 1
  funext β
  rw [w418370 S, w418370 S (Function.update (Function.update A α _) γ _ β)]
  congr 1
  funext m
  by_cases h2 : β = γ
  · rw [h2]
    simp [w296766]
  by_cases h1 : β = α
  · rw [h1]
    simp [Function.update_of_ne hαγ, w296766]
  · simp [Function.update_of_ne h1, Function.update_of_ne h2]

omit [Fact p.Prime] [Fintype σ] in
theorem w280632 (hA : ∀ β, w849085 n (A β)) {α γ : σ} (hαγ : α ≠ γ) {a' c' : ℕ → ℝ → ℝ≥0}
    (ha' : w849085 n fun m => w883580.v036057 p (a' m)) (hc' : w849085 n fun m => w883580.v036057 p (c' m)) (β : σ) :
    w849085 n (Function.update (Function.update A α (fun m => w883580.v036057 p (a' m))) γ
      (fun m => w883580.v036057 p (c' m)) β) := by
  by_cases h2 : β = γ
  · rw [h2]
    simpa using hc'
  by_cases h1 : β = α
  · rw [h1]
    simpa [Function.update_of_ne hαγ] using ha'
  · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using hA β

omit [Fact p.Prime] [Fintype σ] in
private theorem w684829 {α γ : σ} (hαγ : α ≠ γ) (a' c' : ℕ → ℝ → ℝ≥0) (β : σ) (i : ℕ) :
    w883580.v036057 p (Function.update (Function.update A α (fun m => w883580.v036057 p (a' m))) γ
      (fun m => w883580.v036057 p (c' m)) β i) = w883580.v036057 p (Function.update (Function.update A α a') γ c' β i) := by
  by_cases h2 : β = γ
  · rw [h2]
    simp [w296766]
  by_cases h1 : β = α
  · rw [h1]
    simp [Function.update_of_ne hαγ, w296766]
  · simp [Function.update_of_ne h1, Function.update_of_ne h2]

theorem w335382 {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (h : ∀ m, ∀ μ ∈ v383305 p, a (m + 1) μ ≤ c m μ) (hE : w369767 (v908891 E₁ E₂)) (v : ℤ) :
    w372404 S n a c E₁ E₂ (w502244.v272779 p v) =
      w255659 S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ w255659 S n c E₂ := by
  rw [w896503 S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

theorem w038830 {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, w849085 n (B β)) (hF : w369767 F) {α γ : σ}
    (hαγ : α ≠ γ) (h : ∀ m, ∀ μ ∈ v383305 p, B α (m + 1) μ ≤ B γ m μ) (v : ℤ) :
    v896483 S n B (fun ω => Function.update (F ω) α (F ω α + (v : ZMod (p ^ n)) * F ω γ)) =
      v896483 S n B (fun ω => Function.update (F ω) α
        (w339665 (fun ω' => F ω' α) (fun ω' => F ω' γ) (w502244.v272779 p v) ω)) := by
  have hE : w369767 (v908891 (fun ω => F ω α) (fun ω => F ω γ)) := w063112.w949131 (w263571 hF hαγ)
  rw [w656589 S hB hF hαγ, w924303 S hB hαγ (w877378 hF hαγ _),
    w335382 S (hB α) (hB γ) h hE v]
  simp only [Function.update_self, Function.update_of_ne hαγ.symm]
  have hr : (fun ω (β : w130799 α γ) => Function.update (F ω) α (F ω α + (v : ZMod (p ^ n)) * F ω γ) β) =
      fun ω (β : w130799 α γ) => F ω β := by
    funext ω β
    exact Function.update_of_ne β.2.1 _ _
  rw [hr]

theorem w240574 (hW : w356041) (hA : ∀ β, w849085 n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ v383305 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ v383305 p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : w369767 F) {Δ : Type} {Z : w131897 → Δ} (w512847 : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, v050344 Z (y v)) (s : ZMod p) :
    v812354 p N (fun v => v896483 S n A (fun ω => Function.update (F ω) α (w339665 (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) s =
      (N.card : ℝ≥0) • v896483 S n (Function.update (Function.update A α (A α - w518974 N.card (A α) (A γ))) γ (A γ + w518974 N.card (A α) (A γ))) (fun ω => Function.update (F ω) α (w339665 (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω)) ⊞₂ v812354 p N y s := by
  have hu := w263571 hF hαγ
  have hE : w369767 (v908891 (fun ω => F ω α) (fun ω => F ω γ)) := w063112.w949131 hu
  have w617340 : w369767 fun ω (β : w130799 α γ) => F ω β := w063112.w812984 hu
  have hind := w822208 hF w512847 hαγ
  have w449104 : Indep (fun ω (β : w130799 α γ) => F ω β) Z :=
    w512847.mono (fun ω ω' e => by simp only [e]) (fun _ _ e => e)
  have w447083 : ∀ β : w130799 α γ, w849085 n (A β) := fun β => hA β
  have w266954 : w521195 (v896483 S n (fun β : w130799 α γ => A β) fun ω β => F ω β) := (w339247 S w447083).w252960 _ w617340
  have w897961 : v050344 (fun ω (β : w130799 α γ) => F ω β) (v896483 S n (fun β : w130799 α γ => A β) fun ω β => F ω β) :=
    w320221 S w447083 w617340
  have w590255 := w897961.mono (w063112.w240671 Z (fun ω (β : w130799 α γ) => F ω β))
  have hyf : ∀ v ∈ N, v050344 (v908891 Z fun ω (β : w130799 α γ) => F ω β) (y v) :=
    fun v w573381 => (hy v w573381).mono (w063112.w918754 _ _)
  obtain ⟨ha', hc', -⟩ := w305275 hW (hA α) (hA γ) hac hk hd
  have hL : ∀ v ∈ N, v896483 S n A (fun ω => Function.update (F ω) α
      (w339665 (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v =
      w372404 S n (A α) (A γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        ((v896483 S n (fun β : w130799 α γ => A β) fun ω β => F ω β) ⊞₂ y v) := by
    intro v w573381
    induction v using OnePoint.rec with
    | infty => exact absurd rfl (hN _ w573381)
    | coe v =>
      rw [w656589 S hA hF hαγ v]
      obtain ⟨w613879, w636690⟩ := w569116.w838667 S (hA α) (hA γ) hE (v : OnePoint (ZMod p))
      exact (w408906 hind w613879 w636690 w590255 (hyf _ w573381)).2.symm
  have hc := w094371 S hW (hA α) (hA γ) hac hk hd hE hind
    (y := fun v => (v896483 S n (fun β : w130799 α γ => A β) fun ω β => F ω β) ⊞₂ y v)
    (fun v w573381 => w565168.w005887 w590255 (hyf v w573381)) (s : OnePoint (ZMod p))
  rw [w714229.w996528 N _ hL, hc, w620005 N w449104 w266954 w897961 hy]
  have hX' : w372404 S n (A α - w518974 N.card (A α) (A γ)) (A γ + w518974 N.card (A α) (A γ))
      (fun ω => F ω α) (fun ω => F ω γ) (s : OnePoint (ZMod p)) =
      w372404 S n (fun m => w883580.v036057 p (A α m - w518974 N.card (A α) (A γ) m))
        (fun m => w883580.v036057 p (A γ m + w518974 N.card (A α) (A γ) m))
        (fun ω => F ω α) (fun ω => F ω γ) (s : OnePoint (ZMod p)) := by
    unfold w372404 w501155
    rw [w418370 S (A α - _), w418370 S (A γ + _)]
    rfl
  obtain ⟨w903614, w028483⟩ := w569116.w838667 S ha' hc' hE (s : OnePoint (ZMod p))
  rw [hX', (w408906 hind (w903614.smul _) (w565168.w979112 w028483 _) (w565168.w979112 w590255 _)
    (v362312.w489698 hyf _)).2, ← w658576, w520222 S hαγ]
  have hB : ∀ β, w849085 n (Function.update (Function.update A α
      (fun m => w883580.v036057 p ((A α - w518974 N.card (A α) (A γ)) m))) γ
      (fun m => w883580.v036057 p ((A γ + w518974 N.card (A α) (A γ)) m)) β) := by
    intro β
    by_cases h2 : β = γ
    · rw [h2]
      simpa using hc'
    by_cases h1 : β = α
    · rw [h1]
      simpa [Function.update_of_ne hαγ] using ha'
    · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using hA β
  rw [w656589 S hB hF hαγ s]
  simp only [Function.update_self, Function.update_of_ne hαγ]
  congr 3
  congr 1
  funext β
  simp [Function.update_of_ne β.2.1, Function.update_of_ne β.2.2]

theorem w347684 (hW : w356041) (hA : ∀ β, w849085 n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ v383305 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ v383305 p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : w369767 F) {Δ : Type} {Z : w131897 → Δ} (w512847 : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, v050344 Z (y v)) (s : ZMod p) :
    w225675 (v812354 p N (fun v => v896483 S n A (fun ω => Function.update (F ω) α (w339665 (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) s) ^ 2 =
      (N.card : ℝ) ^ 2 * ∑ β, v376252 p n ((Function.update (Function.update A α (A α - w518974 N.card (A α) (A γ))) γ (A γ + w518974 N.card (A α) (A γ))) β) ((Function.update (Function.update A α (A α - w518974 N.card (A α) (A γ))) γ (A γ + w518974 N.card (A α) (A γ))) β) + w225675 (v812354 p N y s) ^ 2 := by
  obtain ⟨ha', hc', -⟩ := w305275 hW (hA α) (hA γ) hac hk hd
  have hB := w280632 (a' := A α - w518974 N.card (A α) (A γ))
    (c' := A γ + w518974 N.card (A α) (A γ)) hA hαγ ha' hc'
  have hU : w369767 fun ω => Function.update (F ω) α
      (w339665 (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω) :=
    w877378 hF hαγ ((s.val : ℕ) : ZMod (p ^ n))
  have hi : Indep (fun ω => Function.update (F ω) α
      (w339665 (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω)) Z :=
    w512847.mono (fun ω ω' e => by simp only [w339665, e]) (fun _ _ e => e)
  rw [w240574 S hW hA hαγ hac hk hd hN hF w512847 hy s, w520222 S hαγ]
  have h0 := w145035 hi (((w339247 S hB).w252960 _ hU).smul (N.card : ℝ≥0)) (w565168.w979112 (w320221 S hB hU) _)
    (v362312.w489698 hy (s : OnePoint (ZMod p)))
  rw [w909958, h0, w889675, mul_pow, ← w569116.w436510, w241033 S hB hB hU]
  simp only [v376252, w684829 hαγ, NNReal.coe_natCast]
  ring

end w883580.Cone
