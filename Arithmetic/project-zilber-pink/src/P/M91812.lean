module
public import P.M43210
public import P.M30952
import P.M59085
import P.M92068
import P.M44795
import P.M91336
import P.M52599

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w989831
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone.w569116

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : w131897 → σ → ZMod (p ^ n)}

omit [W.IsDense] in
theorem w128423 (a : ℕ → ℝ → ℝ≥0) (E : w131897 → ZMod (p ^ n)) :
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
theorem w937349 (f : ℝ → ℝ≥0) : w883580.v036057 p (w883580.v036057 p f) = w883580.v036057 p f := by
  funext μ
  simp only [w883580.v036057, Set.indicator]
  split_ifs <;> rfl

abbrev w553394 (α γ : σ) : Type := {β : σ // β ≠ α ∧ β ≠ γ}

theorem w818533 (hA : ∀ β, w849085 n (A β)) {α γ : σ} (hαγ : α ≠ γ) {G : w131897 → σ → ZMod (p ^ n)}
    (hG : w369767 G) :
    v896483 S n A G = (w255659 S n (A α) (fun ω => G ω α) ⊞₂ w255659 S n (A γ) (fun ω => G ω γ)) ⊞₂
      v896483 S n (fun β : w553394 α γ => A β) (fun ω β => G ω β) := by
  obtain ⟨ℒ, w900957, hmem, -, -⟩ := S.w500293 (E := fun β ω => G ω β) hG
  have hu : ∀ β, w255659 S n (A β) (fun ω => G ω β) ∈ ℒ := fun β => hmem β _ (w616143 S (hA β))
  have huniv : (Finset.univ : Finset σ) =
      insert α (insert γ (Finset.univ.map (Function.Embedding.subtype _ : w553394 α γ ↪ σ))) := by
    ext β
    by_cases h1 : β = α
    · simp [h1]
    by_cases h2 : β = γ
    · simp [h2]
    · simp [h1, h2]
  have w237132 : γ ∉ Finset.univ.map (Function.Embedding.subtype _ : w553394 α γ ↪ σ) := by simp
  have hnα : α ∉ insert γ (Finset.univ.map (Function.Embedding.subtype _ : w553394 α γ ↪ σ)) := by
    simp [hαγ]
  simp only [v896483]
  rw [huniv, w665105 w900957 hnα (fun i _ => hu i), w665105 w900957 w237132 (fun i _ => hu i),
    w900957.w200271 _ (fun i _ => hu _), ← w900957.v084743 (hu α) (hu γ) (w900957.w298875 fun i _ => hu _)]
  rfl

omit [W.IsDense] in
theorem w521558 (hF : w369767 F) {α γ : σ} (hαγ : α ≠ γ) :
    w369767 (v908891 (fun ω (β : w553394 α γ) => F ω β) (v908891 (fun ω => F ω α) (fun ω => F ω γ))) := by
  let f : (σ → ZMod (p ^ n)) →+ (w553394 α γ → ZMod (p ^ n)) × (ZMod (p ^ n) × ZMod (p ^ n)) :=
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
theorem w034379 (hF : w369767 F) {α γ : σ} (hαγ : α ≠ γ) (c : ZMod (p ^ n)) :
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
theorem w976986 (hF : w369767 F) (α γ : σ) : w369767 fun ω β => F ω (Equiv.swap α γ β) := by
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun g β => g (Equiv.swap α γ β)
      invFun := fun g β => g (Equiv.swap α γ β)
      left_inv := fun g => by funext β; simp
      right_inv := fun g => by funext β; simp }
  exact w063112.w523873 hF e

omit [W.IsDense] in
theorem w541469 {Δ : Type} {Z : w131897 → Δ} (hF : w369767 F) (w512847 : Indep F Z) {α γ : σ} (hαγ : α ≠ γ) :
    Indep (v908891 (fun ω => F ω α) (fun ω => F ω γ)) (v908891 Z (fun ω (β : w553394 α γ) => F ω β)) := by
  have h' := (w250976.1 (w521558 hF hαγ)).2.2
  have h : Indep Z (v908891 (fun ω (β : w553394 α γ) => F ω β) (v908891 (fun ω => F ω α) (fun ω => F ω γ))) :=
    w512847.symm.mono (fun _ _ e => e) (fun ω ω' e => by simp only [v908891, e])
  exact (Indep.v084743 h h').1.symm

theorem w104649 {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, w849085 n (B β)) (hF : w369767 F) {α γ : σ}
    (hαγ : α ≠ γ) (v : ZMod p) :
    v896483 S n B (fun ω => Function.update (F ω) α
      (w339665 (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω)) =
      w372404 S n (B α) (B γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        v896483 S n (fun β : w553394 α γ => B β) fun ω β => F ω β := by
  have hl : ∀ ω, w339665 (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω =
      F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ := fun ω => rfl
  simp only [hl]
  rw [w818533 S hB hαγ (w034379 hF hαγ ((v.val : ℕ) : ZMod (p ^ n)))]
  simp only [Function.update_self, Function.update_of_ne hαγ.symm]
  have hr : (fun ω (β : w553394 α γ) =>
      Function.update (F ω) α (F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ) β) =
      fun ω (β : w553394 α γ) => F ω β := by
    funext ω β
    exact Function.update_of_ne β.2.1 _ _
  rw [hr]
  rfl

theorem w417800 {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, w849085 n (B β)) (hF : w369767 F) {α γ : σ}
    (hαγ : α ≠ γ) :
    v896483 S n B (fun ω β => F ω (Equiv.swap α γ β)) =
      w372404 S n (B α) (B γ) (fun ω => F ω α) (fun ω => F ω γ) OnePoint.infty ⊞₂
        v896483 S n (fun β : w553394 α γ => B β) fun ω β => F ω β := by
  rw [w818533 S hB hαγ (w976986 hF α γ)]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hr : (fun ω (β : w553394 α γ) => F ω (Equiv.swap α γ β)) = fun ω (β : w553394 α γ) => F ω β := by
    funext ω β
    rw [Equiv.swap_apply_of_ne_of_ne β.2.1 β.2.2]
  rw [hr]
  rfl

omit [W.IsDense] in
theorem w556909 {α γ : σ} (hαγ : α ≠ γ) (a' c' : ℕ → ℝ → ℝ≥0) (G : w131897 → σ → ZMod (p ^ n)) :
    v896483 S n (Function.update (Function.update A α a') γ c') G =
      v896483 S n (Function.update (Function.update A α (fun m => w883580.v036057 p (a' m))) γ
        (fun m => w883580.v036057 p (c' m))) G := by
  unfold v896483
  congr 1
  funext β
  rw [w128423 S, w128423 S (Function.update (Function.update A α _) γ _ β)]
  congr 1
  funext m
  by_cases h2 : β = γ
  · rw [h2]
    simp [w937349]
  by_cases h1 : β = α
  · rw [h1]
    simp [Function.update_of_ne hαγ, w937349]
  · simp [Function.update_of_ne h1, Function.update_of_ne h2]

theorem w747675 (hW : w356041) (hA : ∀ β, w849085 n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ v383305 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ v383305 p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : w369767 F) {Δ : Type} {Z : w131897 → Δ} (w512847 : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, v050344 Z (y v)) :
    v812354 p N (fun v => v896483 S n A (fun ω => Function.update (F ω) α
        (w339665 (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) OnePoint.infty =
      (N.card : ℝ≥0) • v896483 S n (Function.update (Function.update A α (A α - w518974 N.card (A α) (A γ))) γ
        (A γ + w518974 N.card (A α) (A γ))) (fun ω β => F ω (Equiv.swap α γ β)) ⊞₂
        v812354 p N y OnePoint.infty := by
  have hu := w521558 hF hαγ
  have hE : w369767 (v908891 (fun ω => F ω α) (fun ω => F ω γ)) := w063112.w949131 hu
  have w617340 : w369767 fun ω (β : w553394 α γ) => F ω β := w063112.w812984 hu
  have hind := w541469 hF w512847 hαγ
  have w449104 : Indep (fun ω (β : w553394 α γ) => F ω β) Z :=
    w512847.mono (fun ω ω' e => by simp only [e]) (fun _ _ e => e)
  have w447083 : ∀ β : w553394 α γ, w849085 n (A β) := fun β => hA β
  have w266954 : w521195 (v896483 S n (fun β : w553394 α γ => A β) fun ω β => F ω β) := (w339247 S w447083).w252960 _ w617340
  have w897961 : v050344 (fun ω (β : w553394 α γ) => F ω β) (v896483 S n (fun β : w553394 α γ => A β) fun ω β => F ω β) :=
    w320221 S w447083 w617340
  have w590255 := w897961.mono (w063112.w240671 Z (fun ω (β : w553394 α γ) => F ω β))
  have hyf : ∀ v ∈ N, v050344 (v908891 Z fun ω (β : w553394 α γ) => F ω β) (y v) :=
    fun v w573381 => (hy v w573381).mono (w063112.w918754 _ _)
  obtain ⟨ha', hc', -⟩ := w305275 hW (hA α) (hA γ) hac hk hd
  have hL : ∀ v ∈ N, v896483 S n A (fun ω => Function.update (F ω) α
      (w339665 (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v =
      w372404 S n (A α) (A γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        ((v896483 S n (fun β : w553394 α γ => A β) fun ω β => F ω β) ⊞₂ y v) := by
    intro v w573381
    induction v using OnePoint.rec with
    | infty => exact absurd rfl (hN _ w573381)
    | coe v =>
      rw [w104649 S hA hF hαγ v]
      obtain ⟨w613879, w636690⟩ := w838667 S (hA α) (hA γ) hE (v : OnePoint (ZMod p))
      exact (w408906 hind w613879 w636690 w590255 (hyf _ w573381)).2.symm
  have hc := w094371 S hW (hA α) (hA γ) hac hk hd hE hind
    (y := fun v => (v896483 S n (fun β : w553394 α γ => A β) fun ω β => F ω β) ⊞₂ y v)
    (fun v w573381 => w565168.w005887 w590255 (hyf v w573381)) OnePoint.infty
  rw [w714229.w996528 N _ hL, hc, w620005 N w449104 w266954 w897961 hy]
  have hX' : w372404 S n (A α - w518974 N.card (A α) (A γ)) (A γ + w518974 N.card (A α) (A γ))
      (fun ω => F ω α) (fun ω => F ω γ) OnePoint.infty =
      w372404 S n (fun m => w883580.v036057 p (A α m - w518974 N.card (A α) (A γ) m))
        (fun m => w883580.v036057 p (A γ m + w518974 N.card (A α) (A γ) m))
        (fun ω => F ω α) (fun ω => F ω γ) OnePoint.infty := by
    unfold w372404 w501155
    rw [w128423 S (A α - _), w128423 S (A γ + _)]
    rfl
  obtain ⟨w903614, w028483⟩ := w838667 S ha' hc' hE OnePoint.infty
  rw [hX', (w408906 hind (w903614.smul _) (w565168.w979112 w028483 _) (w565168.w979112 w590255 _)
    (v362312.w489698 hyf _)).2, ← w658576, w556909 S hαγ]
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
  rw [w417800 S hB hF hαγ]
  simp only [Function.update_self, Function.update_of_ne hαγ]
  congr 3
  congr 1
  funext β
  simp [Function.update_of_ne β.2.1, Function.update_of_ne β.2.2]

end w883580.Cone.w989831
