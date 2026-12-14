module
public import P.M33943
public import P.M91076
public import P.M94726
public import P.M47680
public import P.M74270
public import P.M32292
public import P.M25964
public import P.M22460
public import P.M81169
public import P.M14974
public import P.M88747
public import P.M62551
public import P.M68863
public import P.M11961
public import P.M90316

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w061780

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem w113535 {Ξ w264715 : W.M.F} (h : w560912.w880964 Ξ w264715) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, w560912.w746031 Ξ w264715 (u i)) : w560912.w746031 Ξ w264715 (w381257 s u) := by
  unfold w381257
  have hl : ∀ i ∈ s.toList, w560912.w746031 Ξ w264715 (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.w906249 0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.w867545 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

omit [W.IsDense] in
private theorem w360199 {Γ : Type} (Z : w131897 → Γ) : w080701.v050344 Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [w903466.v720974]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [w903466.v720974]

omit [W.IsDense] in
private theorem w185167 {Γ : Type} {Z : w131897 → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, w080701.v050344 Z (u i)) : w080701.v050344 Z (w381257 s u) := by
  unfold w381257
  have hl : ∀ i ∈ s.toList, w080701.v050344 Z (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact w360199 Z
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact w849039.w005887 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

private theorem w112282 {Γ Δ : Type} {Z₁ : w131897 → Γ} {Z₂ : w131897 → Δ} (hi : w080701.Indep Z₁ Z₂)
    {x x' y : W.M.F} (hx : w521195 x) (hx' : w521195 x') (hxx : w521195 (x ⊞₂ x')) (fx : w080701.v050344 Z₁ x)
    (fx' : w080701.v050344 Z₁ x') (hy : w080701.v050344 Z₂ y) : (x ⊞₂ x') ⊞₂ y = x ⊞₂ (x' ⊞₂ y) := by
  have h := (w986775 hi hx hx' hxx fx fx' (w360199 Z₂) hy).2.2
  rw [w360789, w305512] at h
  exact h.symm

omit [W.IsDense] in
private theorem w967119 (Ξ x : W.M.F) : w080701.w623087 Ξ x x :=
  le_antisymm ((w710531 Ξ x x).trans (by simp)) (w794165 Ξ x x)

omit [Fact p.Prime] [W.IsDense] in
private theorem w002832 {α β : ℝ → ℝ≥0} (hα : w485894 p α) (hβ : w485894 p β) : w485894 p (α - β) := by
  refine ⟨hα.1.sub hβ.1, ?_⟩
  obtain ⟨B, hB⟩ := hα.2
  refine ⟨B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact tsub_le_self.trans (hB ⟨μ, hμ, rfl⟩)

private theorem w582609 (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) :
    ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧
      (∀ γ i, w485894 p γ → i < n → D.w173384 γ (w339665 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v) ∈ 𝒦 ∧
        D.w173384 γ (w734374 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v) ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, w521195 x ∧ w080701.v050344 (v908891 E₁ E₂) x := by
  have hd := w369767.w993734 hE
  set G : w131897 → Fin 2 × Fin n → ZMod p := fun ω a => (w117678 p ↑a.2 ∘ ![E₁, E₂] a.1) ω with hG
  obtain ⟨T, w404670, w857782⟩ : ∃ T : (Fin 2 × Fin n → ZMod p) ≃ (Fin 2 × Fin n → ZMod p),
      (∀ x (i : Fin n), T x (0, i) = w339665 (fun _ : Unit => x (0, i)) (fun _ => x (1, i)) v ()) ∧
      (∀ x (i : Fin n), T x (1, i) = w734374 (fun _ : Unit => x (0, i)) (fun _ => x (1, i)) v ()) := by
    cases v with
    | infty =>
      refine ⟨⟨fun x a => x (Fin.rev a.1, a.2), fun x a => x (Fin.rev a.1, a.2), ?_, ?_⟩, ?_, ?_⟩
      · intro x; funext a; simp
      · intro x; funext a; simp
      · intro x i; rfl
      · intro x i; rfl
    | coe s =>
      refine ⟨⟨fun x a => if a.1 = 0 then x (0, a.2) + (s.val : ZMod p) * x (1, a.2) else x a,
        fun x a => if a.1 = 0 then x (0, a.2) - (s.val : ZMod p) * x (1, a.2) else x a, fun x => ?_, fun x => ?_⟩,
        ?_, ?_⟩
      · funext ⟨α, i⟩; fin_cases α <;> simp
      · funext ⟨α, i⟩; fin_cases α <;> simp
      · intro x i; simp [w339665]
      · intro x i; simp [w734374]
  have hU : w369767 fun ω => T (G ω) := w063112.w523873 hd T
  obtain ⟨𝒦, w947021, w789783, hfix, -⟩ := D.flat (E := fun a ω => T (G ω) a) hU
  refine ⟨𝒦, w947021, fun γ i hγ hi => ⟨?_, ?_⟩, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono ?_⟩⟩
  · have h : w339665 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v = fun ω => T (G ω) (0, ⟨i, hi⟩) := by
      funext ω; rw [w404670]; cases v <;> simp [w339665, hG]
    rw [h]; exact w789783 γ _ hγ
  · have h : w734374 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v = fun ω => T (G ω) (1, ⟨i, hi⟩) := by
      funext ω; rw [w857782]; cases v <;> simp [w734374, hG]
    rw [h]; exact w789783 γ _ hγ
  · intro ω ω' h
    simp only [Prod.mk.injEq] at h
    have w468745 : G ω = G ω' := by
      funext ⟨α, i⟩; fin_cases α <;> simp [hG, h.1, h.2]
    funext a; simp only [w468745]

private theorem w079417 {e e' : w131897 → ZMod p} (he : w369767 (v908891 e e')) {α β : ℝ → ℝ≥0} (hα : w485894 p α)
    (hβ : w485894 p β) (hle : β ≤ α) (v : OnePoint (ZMod p)) :
    D.w173384 α (w339665 e e' v) ⊞₂ D.w173384 β (w734374 e e' v) =
      D.w173384 (α - β) (w339665 e e' v) ⊞₂ (D.w173384 β e ⊞₂ D.w173384 β e') := by
  have hd : w485894 p (α - β) := by
    refine ⟨hα.1.sub hβ.1, ?_⟩
    obtain ⟨B, hB⟩ := hα.2
    refine ⟨B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    exact tsub_le_self.trans (hB ⟨μ, hμ, rfl⟩)
  have hl := w418397 (p := p) he v
  have w706694 : w369767 (w339665 e e' v) := (w250976.mp hl.1).1
  obtain ⟨𝒦, hK, hmem, -⟩ := D.flat (E := ![w339665 e e' v, w734374 e e' v]) (w369767.w224264 hl.1)
  have h1 : D.w173384 (α - β) (w339665 e e' v) ∈ 𝒦 := by simpa using hmem _ 0 hd
  have h2 : D.w173384 β (w339665 e e' v) ∈ 𝒦 := by simpa using hmem _ 0 hβ
  have h3 : D.w173384 β (w734374 e e' v) ∈ 𝒦 := by simpa using hmem _ 1 hβ
  have hsplit : D.w173384 α (w339665 e e' v) = D.w173384 (α - β) (w339665 e e' v) ⊞₂ D.w173384 β (w339665 e e' v) := by
    rw [← D.add hd hβ w706694, tsub_add_cancel_of_le hle]
  rw [hsplit, hK.v084743 h1 h2 h3, w848934 D he hβ v]

private theorem w218577 (hp : 3 ≤ p) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (hca : ∀ v i, ∀ μ ∈ v383305 p, c v i μ ≤ a v i μ) (i : ℕ) :
    ∫ μ, (2 * (∑ v ∈ N, (((w883580.v036057 p (a v i) - w883580.v036057 p (c v i)) μ : ℝ) / 2 + w883580.v036057 p (c v i) μ)) ^ 2 +
        ((μ.toNNReal * w322081 N (fun v => (w883580.v036057 p (a v i) - w883580.v036057 p (c v i)) μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 /
          2) ∂D.m =
      ∫ μ in v383305 p, ((1 / 2) * (∑ v ∈ N, ((a v i μ : ℝ) + c v i μ)) ^ 2 +
        (1 / 2) * (w975879 N (a - c) i μ : ℝ) ^ 2) ∂w099946 p := by
  have w743437 : MeasurableSet (v383305 p) := measurableSet_Ioo
  rw [D.w288990 hp, ← integral_indicator w743437]
  congr 1
  funext μ
  by_cases hμ : μ ∈ v383305 p
  · rw [Set.indicator_of_mem hμ]
    simp only [w883580.v036057, Pi.sub_apply, Set.indicator_of_mem hμ, w975879]
    have hs : ∑ v ∈ N, (((a v i μ - c v i μ : ℝ≥0) : ℝ) / 2 + (c v i μ : ℝ)) =
        (∑ v ∈ N, ((a v i μ : ℝ) + c v i μ)) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [NNReal.coe_sub (hca v i μ hμ)]
      ring
    rw [hs]
    ring
  · rw [Set.indicator_of_notMem hμ]
    have h0 : w322081 N (fun _ => (0 : ℝ≥0)) = 0 := le_antisymm ((w442408 N _).trans (by simp)) bot_le
    simp [w883580.v036057, Set.indicator_of_notMem hμ, h0]

omit [W.IsDense] in
private theorem w914278 {e e' : w131897 → ZMod p} (he : w369767 (v908891 e e')) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ)
    (v : OnePoint (ZMod p)) : w080701.v050344 (v908891 e e') (D.w173384 γ (w734374 e e' v)) := by
  cases v with
  | infty =>
    have h := w369288 D he hγ ((0 : ZMod p) : OnePoint (ZMod p))
    have hl : w339665 e e' ((0 : ZMod p) : OnePoint (ZMod p)) = e := by funext ω; simp [w339665]
    rw [hl] at h
    simpa [w734374] using h
  | coe s => simpa [w734374, w339665] using w369288 D he hγ OnePoint.infty

omit [W.IsDense] in
private theorem w337554 {Δ : Type} (Z : w131897 → Δ) {i k : ℕ} (hik : i < k) (w999132 : k ≤ n) :
    w704569 (v908891 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂)) (v908891 Z (w035907 k ![E₁, E₂])) := by
  intro ω ω' h
  have hL := congrArg Prod.snd h
  have h0 := congrFun hL 0
  have h1 := congrFun hL 1
  simp only [w035907, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  simp only [v908891, Function.comp]
  rw [← w480008 hik w999132 (E₁ ω), ← w480008 hik w999132 (E₂ ω), h0, h1, w480008 hik w999132, w480008 hik w999132]

private theorem w886257 (hE : w369767 (v908891 E₁ E₂)) {Δ : Type} {Z : w131897 → Δ}
    (w512847 : w080701.Indep (v908891 E₁ E₂) Z) {α β : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (hα : ∀ v i, w485894 p (α v i))
    (hβ : ∀ v i, w485894 p (β v i)) (hle : ∀ v i, β v i ≤ α v i) (s : OnePoint (ZMod p)) (k : ℕ) (hk : k ≤ n) :
    ∀ {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, w080701.v050344 Z (y v)) →
      w225675 (v812354 p N (fun v => w381257 (Finset.range k) (fun i => D.w173384 (α v i) (w339665 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v) ⊞₂
              D.w173384 (β v i) (w734374 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v)) ⊞₂ y v) s) ^ 2 =
        ∑ i ∈ Finset.range k, ∫ μ, (2 * (∑ v ∈ N, (((α v i - β v i) μ : ℝ) / 2 + β v i μ)) ^ 2 +
          ((μ.toNNReal * w322081 N (fun v => (α v i - β v i) μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂D.m +
        w225675 (v812354 p N y s) ^ 2 := by
  induction k with
  | zero =>
    intro y hy
    simp [w381257, w305512]
  | succ k ih =>
    intro y hy
    have w999132 : k < n := hk
    have he : w369767 (v908891 (w117678 p k ∘ E₁) (w117678 p k ∘ E₂)) := w352282.w143573 hE w999132
    have w960514 : w369767 fun ω α => ![E₁, E₂] α ω := w369767.w224264 hE
    have w226872 := w481628 w960514 (i := k) w999132.le
    have hf1 : w704569 (v908891 (w117678 p k ∘ E₁) (w117678 p k ∘ E₂)) (w432545 k ![E₁, E₂]) := by
      intro ω ω' h
      have h0 := congrFun h ⟨((0 : Fin 2), ⟨k, w999132⟩), le_rfl⟩
      have h1 := congrFun h ⟨((1 : Fin 2), ⟨k, w999132⟩), le_rfl⟩
      simp only [w432545, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      simp only [v908891, Function.comp, h0, h1]
    have hi1 : w080701.Indep (v908891 (w117678 p k ∘ E₁) (w117678 p k ∘ E₂)) (w035907 k ![E₁, E₂]) :=
      w226872.symm.mono hf1 (fun _ _ h => h)
    have w647901 : w704569 (v908891 (v908891 (w117678 p k ∘ E₁) (w117678 p k ∘ E₂)) (w035907 k ![E₁, E₂])) (v908891 E₁ E₂) := by
      intro ω ω' h
      have h1 : E₁ ω = E₁ ω' := congrArg Prod.fst h
      have h2 : E₂ ω = E₂ ω' := congrArg Prod.snd h
      refine Prod.ext (Prod.ext (by simp [h1]) (by simp [h2])) (funext fun α => ?_)
      fin_cases α <;> simp [w035907, h1, h2]
    have w264240 := w512847.mono w647901 (fun _ _ h => h)
    have hind := (Indep.v084743 w264240.symm hi1).2
    have w671170 : ∀ v, ∀ i < k, w080701.v050344 (v908891 Z (w035907 k ![E₁, E₂]))
        (D.w173384 (α v i) (w339665 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v) ⊞₂
          D.w173384 (β v i) (w734374 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v)) := by
      intro v i hi
      have w429416 : w369767 (v908891 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂)) := w352282.w143573 hE (by omega)
      exact (w849039.w005887 (w369288 D w429416 (hα v i) v) (w914278 w429416 (hβ v i) v)).mono
        (w337554 Z hi w999132.le)
    have w193101 : ∀ v ∈ N, w080701.v050344 (v908891 Z (w035907 k ![E₁, E₂]))
        (w381257 (Finset.range k) (fun i => D.w173384 (α v i) (w339665 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v) ⊞₂
          D.w173384 (β v i) (w734374 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v)) ⊞₂ y v) := by
      intro v w573381
      exact w849039.w005887 (w185167 _ _ fun i hi => w671170 v i (Finset.mem_range.mp hi))
        ((hy v w573381).mono (fun _ _ h => congrArg Prod.fst h))
    have hsplit : ∀ v ∈ N,
        w381257 (Finset.range (k + 1)) (fun i => D.w173384 (α v i) (w339665 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v) ⊞₂
          D.w173384 (β v i) (w734374 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v)) ⊞₂ y v =
        (D.w173384 (α v k - β v k) (w339665 (w117678 p k ∘ E₁) (w117678 p k ∘ E₂) v) ⊞₂
          (D.w173384 (β v k) (w117678 p k ∘ E₁) ⊞₂ D.w173384 (β v k) (w117678 p k ∘ E₂))) ⊞₂
          (w381257 (Finset.range k) (fun i => D.w173384 (α v i) (w339665 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v) ⊞₂
            D.w173384 (β v i) (w734374 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v)) ⊞₂ y v) := by
      intro v w573381
      obtain ⟨𝒦, w209780, hmem, w031074⟩ := w582609 (D := D) hE v
      have hP : ∀ i < n, (D.w173384 (α v i) (w339665 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v) ⊞₂
          D.w173384 (β v i) (w734374 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v)) ∈ 𝒦 := fun i hi =>
        w209780.box _ (hmem _ i (hα v i) hi).1 _ (hmem _ i (hβ v i) hi).2
      have hR : w381257 (Finset.range k) (fun i => D.w173384 (α v i) (w339665 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v) ⊞₂
          D.w173384 (β v i) (w734374 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v)) ∈ 𝒦 :=
        w209780.w298875 fun i hi => hP i (by simp at hi; omega)
      rw [w368836.w447227 w209780 (fun i hi => hP i (by omega)), w661912 (w381257 _ _)]
      rw [w112282 w512847 (w031074 _ (hP k w999132)).1 (w031074 _ hR).1 (w031074 _ (w209780.box _ (hP k w999132) _ hR)).1
        (w031074 _ (hP k w999132)).2 (w031074 _ hR).2 (hy v w573381)]
      rw [w079417 he (hα v k) (hβ v k) (hle v k) v]
    have w134881 := w745757 D he hind N (fun v => α v k - β v k) (fun v => β v k)
      (fun v => w002832 (hα v k) (hβ v k)) (fun v => hβ v k) w193101 s
    rw [w996528 hsplit s, w134881, ih (by omega) hy, Finset.sum_range_succ]
    ring

theorem w942401 {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, w849085 n (a v)) (hc : ∀ v, w849085 n (c v))
    (hca : ∀ v i, ∀ μ ∈ v383305 p, c v i μ ≤ a v i μ) (hE : w369767 (v908891 E₁ E₂)) {Δ : Type} {Z : w131897 → Δ}
    (w512847 : Indep (v908891 E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, v050344 Z (y v)) (s : OnePoint (ZMod p)) :
    w225675 (v812354 p N (fun v => w372404 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s) ^ 2 ≤
      ∑ m ∈ Finset.range n, ∫ μ in v383305 p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (w975879 N (a - c) m μ : ℝ) ^ 2) ∂w099946 p + w225675 (v812354 p N y s) ^ 2 := by

  rcases n with _ | j
  · have h0 : ∀ v, w372404 S 0 (a v) (c v) E₁ E₂ v ⊞₂ y v = y v := by
      intro v
      simp [w372404, w501155, w255659, w381257, w305512]
    simp only [h0, Finset.range_zero, Finset.sum_empty, zero_add, le_refl]
  · have hp : 3 ≤ p := le_trans (by norm_num) S.w868376
    have w960514 : w369767 fun ω α => ![E₁, E₂] α ω := w369767.w224264 hE
    have w334929 : w080701.Indep (fun ω α => ![E₁, E₂] α ω) Z := w512847.mono (by
      intro ω ω' h
      have h1 : E₁ ω = E₁ ω' := congrArg Prod.fst h
      have h2 : E₂ ω = E₂ ω' := congrArg Prod.snd h
      funext α
      fin_cases α <;> simp [h1, h2]) (fun _ _ h => h)
    obtain ⟨B, hB, w182151⟩ := w369767.w503276 w960514 w334929
    obtain ⟨w264715, w339905, -, -, hoff, w430034⟩ := w697326 (W := W) w960514 hB
    have w466561 : ∀ v i, w883580.v036057 p (c v i) ≤ w883580.v036057 p (a v i) := by
      intro v i μ
      unfold w883580.v036057
      by_cases hμ : μ ∈ v383305 p
      · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ]
        exact hca v i μ hμ
      · rw [Set.indicator_of_notMem hμ, Set.indicator_of_notMem hμ]
    have w833458 : ∀ v, w417445 D (j + 1) (a v) (c v) E₁ E₂ v = w381257 (Finset.range (j + 1)) (fun i =>
        D.w173384 (w883580.v036057 p (a v i)) (w339665 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v) ⊞₂
          D.w173384 (w883580.v036057 p (c v i)) (w734374 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v)) := by
      intro v
      obtain ⟨𝒦, w209780, hmem, -⟩ := w582609 (D := D) hE v
      rw [w209780.w761187 (fun i hi => (hmem _ i (w945975 (ha v) i) (Finset.mem_range.mp hi)).1)
        (fun i hi => (hmem _ i (w945975 (hc v) i) (Finset.mem_range.mp hi)).2)]
      rfl
    have hfd : ∀ i, w704569 (v908891 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂)) (fun ω α => w117678 p i (![E₁, E₂] α ω)) := by
      intro i ω ω' h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      simp only [v908891, Function.comp, h0, h1]
    have w128090 : ∀ v, w560912.w746031 (w075987 W (j + 1) ![E₁, E₂]) w264715 (w417445 D (j + 1) (a v) (c v) E₁ E₂ v) := by
      intro v
      rw [w833458 v]
      refine w113535 w339905 _ _ fun i hi => w339905.w867545 ?_ ?_
      · exact w430034 i (Finset.mem_range.mp hi) _
          ((w369288 D (w352282.w143573 hE (Finset.mem_range.mp hi)) (w945975 (ha v) i) v).mono (hfd i))
      · exact w430034 i (Finset.mem_range.mp hi) _
          ((w914278 (w352282.w143573 hE (Finset.mem_range.mp hi)) (w945975 (hc v) i) v).mono (hfd i))
    have w028350 : ∀ v ∈ N, w560912.w746031 (w075987 W (j + 1) ![E₁, E₂]) w264715 (w417445 D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) :=
      fun v w573381 => w339905.w867545 (w128090 v) (hoff _ ((hy v w573381).v187697 w182151))
    have w752278 : ∀ v ∈ N, w080701.w623087 (w075987 W (j + 1) ![E₁, E₂]) (w372404 S (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v)
        (w417445 D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) := by
      intro v w573381
      refine (w885876 w339905 (w128090 v) (hoff _ ((hy v w573381).v187697 w182151))
        (w948699 S (ha v) (hc v) hE v) (w967119 _ _)).2 ?_
      obtain ⟨𝒦, w209780, hmem, w031074⟩ := w582609 (D := D) hE v
      have hdl : w417445 D (j + 1) (a v) (c v) E₁ E₂ v ∈ 𝒦 := by
        rw [w833458 v]
        exact w209780.w298875 fun i hi => w209780.box _ (hmem _ i (w945975 (ha v) i) (Finset.mem_range.mp hi)).1 _
          (hmem _ i (w945975 (hc v) i) (Finset.mem_range.mp hi)).2
      have hl := w418397 (p := p) hE v
      have w745081 : w521195 (w372404 S (j + 1) (a v) (c v) E₁ E₂ v) :=
        w352282.w973160 (w005909 S (ha v)) (w005909 S (hc v)) hl.1
      have hfl : w080701.v050344 (v908891 E₁ E₂) (w372404 S (j + 1) (a v) (c v) E₁ E₂ v) :=
        w849039.w005887 ((w811294 S (ha v) hl.1.v206528).mono fun ω ω' h => congrArg Prod.fst (hl.2.1 ω ω' h))
          ((w811294 S (hc v) hl.1.snd).mono fun ω ω' h => congrArg Prod.snd (hl.2.1 ω ω' h))
      rw [w145035 w512847 (w031074 _ hdl).1 (w031074 _ hdl).2 (hy v w573381), w145035 w512847 w745081 hfl (hy v w573381)]
    have h1 := (w690612 w339905 N w028350 w752278 s).1
    have hcong : v812354 p N (fun v => w417445 D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) s =
        v812354 p N (fun v => w381257 (Finset.range (j + 1)) (fun i =>
          D.w173384 (w883580.v036057 p (a v i)) (w339665 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v) ⊞₂
            D.w173384 (w883580.v036057 p (c v i)) (w734374 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) v)) ⊞₂ y v) s :=
      w996528 (fun v _ => by rw [w833458 v]) s
    rw [hcong] at h1
    have h2 := w886257 (D := D) (N := N) hE w512847 (α := fun v i => w883580.v036057 p (a v i))
      (β := fun v i => w883580.v036057 p (c v i)) (fun v i => w945975 (ha v) i) (fun v i => w945975 (hc v) i) w466561 s
      (j + 1) le_rfl hy
    have h3 := pow_le_pow_left₀ (w603083 _) h1 2
    rw [h2] at h3
    refine h3.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun i _ => w218577 (D := D) hp hca i

end w883580.Cone
