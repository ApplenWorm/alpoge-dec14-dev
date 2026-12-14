module
public import P.M61790
public import P.M67075
public import P.M05742
public import P.M50049
public import P.M94726
public import P.M74270
public import P.M82390
public import P.M99724
public import P.M25964
public import P.M83477
public import P.M74183
public import P.M70893
public import P.M62551
public import P.M88747
public import P.M41576
public import P.M50030
public import P.M14974
public import P.M52599
public import P.M94857
public import P.M90316

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w816737
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} {r n : ℕ}

variable (S : w911996 D)

omit [W.IsDense] in
private theorem w115814 {Ξ w264715 : W.M.F} (h : w560912.w880964 Ξ w264715) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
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
private theorem w578672 (Ξ x : W.M.F) : w080701.w623087 Ξ x x :=
  le_antisymm ((w710531 Ξ x x).trans (by simp)) (w794165 Ξ x x)

private theorem w750216 {R σ : Type} [CommRing R] [Fintype R] [Fintype σ] [DecidableEq σ]
    {X : w131897 → σ → R} (hX : w369767 X) (g : Matrix σ σ R) (k : σ) (hk : g k k = 1) :
    w369767 fun ω => ∑ l, g k l * X ω l := by
  let f : (σ → R) →+ R :=
    { toFun := fun x => ∑ l, g k l * x l
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := by
    intro t
    refine ⟨Pi.single k t, ?_⟩
    simp [f, Pi.single_apply, hk]
  exact hX.comp (w904530 f hf)

private theorem w517227 {m : ℕ} (x : ZMod (p ^ (m + 1))) :
    w117678 p 0 x = ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  unfold w117678
  rw [pow_zero, Nat.div_one]

omit [Fact p.Prime] in
private theorem w242680 {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 m a) (i : ℕ) : w485894 p (a i) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact ⟨hm i, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB i μ⟩⟩

omit [Fact p.Prime] in
private theorem w844983 : w485894 p (0 : ℝ → ℝ≥0) :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩

omit [Fact p.Prime] in
private theorem w006233 : w883580.v036057 p (0 : ℝ → ℝ≥0) = 0 := by
  funext μ; unfold w883580.v036057; simp

theorem w780610 {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) {Δ : Type} {Z' : w131897 → Δ}
    (w517611 : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (T : OnePoint (ZMod p) → w228079 r)
    (hT : ∀ v, w192414 n (T v)) (ℓ : OnePoint (ZMod p) → v617641) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, v050344 Z' (y v)) (s : OnePoint (ZMod p)) :
    w225675 (v812354 p N (fun v => w497057 S n (T v) Z (ℓ v) ⊞₂ y v) s) ≤
      w225675 (v812354 p N (fun v => w381257 (Finset.range n) (fun j => w111431 D (fun i => T v i j) (w471044 Z j) (ℓ v)) ⊞₂
        y v) s) := by
  classical
  rcases n with _ | m
  · have h0 : ∀ v, w497057 S 0 (T v) Z (ℓ v) ⊞₂ y v =
        w381257 (Finset.range 0) (fun j => w111431 D (fun i => T v i j) (w471044 Z j) (ℓ v)) ⊞₂ y v := by
      intro v
      have hc : ∀ (a : ℕ → ℝ → ℝ≥0) (X : w131897 → ZMod (p ^ 0)), w883580.w255659 S 0 a X = 0 := by
        intro a X
        simp [w883580.w255659, w381257]
      have hz : ∀ (a : Fin (r + 1) → ℕ → ℝ → ℝ≥0) (X : w131897 → Fin (r + 1) → ZMod (p ^ 0)),
          w883580.Cone.v896483 S 0 a X = 0 := by
        intro a X
        exact w352282.w131576 fun α _ => hc _ _
      have ht : w497057 S 0 (T v) Z (ℓ v) = 0 := by
        rcases ℓ v with _ | u
        · exact hz _ _
        · exact hz _ _
      have hb : (w381257 (Finset.range 0) fun j => w111431 D (fun i => T v i j) (w471044 Z j) (ℓ v)) = 0 :=
        w352282.w131576 (by simp)
      rw [ht, hb]
    exact le_of_eq (congrArg w225675 (w996528 (fun v _ => h0 v) s))
  · have hp : 3 ≤ p := le_trans (by norm_num) S.w868376
    set E : Fin (r + 1) → w131897 → ZMod (p ^ (m + 1)) := fun α ω => Z ω α with hE
    have w960514 : w369767 fun ω α => E α ω := w512847
    obtain ⟨B, hB, w182151⟩ := w369767.w503276 w960514 w517611
    obtain ⟨w264715, w339905, -, -, hoff, w430034⟩ := w697326 (W := W) w960514 hB
    have hud : ∀ j < m + 1, w369767 (w471044 Z j) := by
      intro j hj
      have h := w695525.w775807 w960514
      let f : (Fin (r + 1) × Fin (m + 1) → ZMod p) →+ (Fin (r + 1) → ZMod p) :=
        { toFun := fun x α => x (α, ⟨j, hj⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hf : Function.Surjective f := fun z => ⟨fun q => z q.1, rfl⟩
      exact h.comp (w904530 f hf)
    have w054073 : ∀ v i j, w485894 p (T v i j) := fun v i j => w242680 (hT v i) j
    have w549478 : ∀ v (w : v617641), ∀ j < m + 1, w521195 (w111431 D (fun i => T v i j) (w471044 Z j) w) ∧
        v050344 (w471044 Z j) (w111431 D (fun i => T v i j) (w471044 Z j) w) :=
      fun v w j hj => w014689 (hud j hj) (fun i => w054073 v i j) w
    have w839498 : ∀ v (w : v617641), w560912.w746031 (w075987 W (m + 1) E) w264715
        (w381257 (Finset.range (m + 1)) fun j => w111431 D (fun i => T v i j) (w471044 Z j) w) := fun v w =>
      w115814 w339905 _ _ fun j hj => w430034 j (Finset.mem_range.mp hj) _ (w549478 v w j (Finset.mem_range.mp hj)).2
    have w854536 : ∀ v (w : v617641), w521195 (w381257 (Finset.range (m + 1)) fun j => w111431 D (fun i => T v i j) (w471044 Z j) w) ∧
        v050344 Z (w381257 (Finset.range (m + 1)) fun j => w111431 D (fun i => T v i j) (w471044 Z j) w) := by
      intro v w
      obtain ⟨𝒦, w209780, hmem, w031074⟩ := w867128 (D := D) w512847 w
      exact w031074 _ (w209780.w298875 fun j hj => hmem _ (fun i => w054073 v i j) j (Finset.mem_range.mp hj))
    have w137697 : ∀ v (w : v617641), w080701.w623087 (w075987 W (m + 1) E) (w497057 S (m + 1) (T v) Z w)
        (w381257 (Finset.range (m + 1)) fun j => w111431 D (fun i => T v i j) (w471044 Z j) w) := by
      intro v w
      cases w with
      | none =>
        obtain ⟨𝒦, w209780, hmem, -⟩ := w867128 (D := D) w512847 none
        let g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (m + 1))) := 1
        have w745081 : ∀ α, v957874 (g α) E = fun ω => Z ω α := by
          intro α
          funext ω
          simp [g, v957874, Matrix.one_apply, hE]
        have hunif : ∀ α, w369767 (v957874 (g α) E) := by
          intro α
          rw [w745081 α]
          exact w512847.comp (w904530 (Pi.evalAddMonoidHom (fun _ => ZMod (p ^ (m + 1))) α)
            (fun t => ⟨fun _ => t, rfl⟩))
        have hut : ∀ i < m + 1, ∀ k, w369767 fun ω => w471044 Z i ω k := fun i hi k =>
          (hud i hi).comp (w904530 (Pi.evalAddMonoidHom (fun _ => ZMod p) k) (fun t => ⟨fun _ => t, rfl⟩))
        let γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0 := fun α i => w883580.v036057 p (T v (Fin.rev α) i)
        let x : Fin (r + 1) → W.M.F := fun α => w883580.w255659 S (m + 1) (T v (Fin.rev α)) (v957874 (g α) E)
        have key := w667821 w960514 g isUnit_one γ
          (fun α i => w883580.Cone.w061780.w945975 (hT v (Fin.rev α)) i) x
          (fun α => w883580.Cone.w061780.w811294 S (hT v (Fin.rev α)) (hunif α))
          (fun α => w883580.Cone.w784825 S (hT v (Fin.rev α)) (hunif α)) hp
        have hx : w381257 Finset.univ x = w497057 S (m + 1) (T v) Z none := by
          simp only [x, w745081]
          rfl
        have hdl : ∀ α i, w020511 i (g α) E = fun ω => w471044 Z i ω α := by
          intro α i
          funext ω
          simp [w020511, v957874, w517227, g, Matrix.one_apply, apply_ite, w471044, hE]
        have hb : ∀ α, ∀ i < m + 1, D.w173384 (γ α i) (w020511 i (g α) E) ∈ 𝒦 := by
          intro α i hi
          have h1 := hmem (Pi.single (Fin.rev α) (T v (Fin.rev α) i)) (fun k => by
            by_cases hk : k = Fin.rev α
            · subst hk
              simpa using w054073 v (Fin.rev α) i
            · simpa [Pi.single_eq_of_ne hk] using (w844983 (p := p))) i hi
          have hs : w111431 D (Pi.single (Fin.rev α) (T v (Fin.rev α) i)) (w471044 Z i) none =
              D.w173384 (γ α i) (w020511 i (g α) E) := by
            rw [hdl]
            simp only [w111431]
            rw [w352282.w191323 (Finset.mem_univ α) (fun k _ hk => by
              rw [Pi.single_eq_of_ne (fun h => hk (Fin.rev_injective h)), w006233]
              exact D.v665726 (hut i hi k))]
            simp [γ]
          rw [← hs]
          exact h1
        rw [← hx]
        have hc := w209780.w132189 (s := Finset.univ) (t := Finset.range (m + 1))
          (u := fun α i => D.w173384 (γ α i) (w020511 i (g α) E)) (fun α _ i hi => hb α i (Finset.mem_range.mp hi))
        rw [hc] at key
        convert key using 1
        simp only [w111431, γ, hdl]
      | some u =>
        obtain ⟨𝒦, w209780, hmem, -⟩ := w867128 (D := D) w512847 (some u)
        let g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (m + 1))) := w846005 r (u : ZMod (p ^ (m + 1)))
        have hgU : IsUnit g := by
          rw [Matrix.isUnit_iff_isUnit_det]
          simp only [g, w507908]
          exact isUnit_one
        have w745081 : ∀ α, v957874 (g α) E = fun ω => w786356 (u : ZMod (p ^ (m + 1))) (Z ω) α := by
          intro α
          funext ω
          simp [g, v957874, w786356, Matrix.mulVec, dotProduct, hE]
        have hunif : ∀ α, w369767 (v957874 (g α) E) := fun α =>
          w750216 w512847 g α ((w747695 (r := r) _).2 α)
        have hut : ∀ i < m + 1, ∀ k, w369767 fun ω => w786356 (u : ZMod p) (w471044 Z i ω) k := by
          intro i hi k
          simpa [w786356, Matrix.mulVec, dotProduct] using
            w750216 (hud i hi) (w846005 r (u : ZMod p)) k ((w747695 (r := r) _).2 k)
        let γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0 := fun α i => w883580.v036057 p (T v α i)
        let x : Fin (r + 1) → W.M.F := fun α => w883580.w255659 S (m + 1) (T v α) (v957874 (g α) E)
        have key := w667821 w960514 g hgU γ (fun α i => w883580.Cone.w061780.w945975 (hT v α) i) x
          (fun α => w883580.Cone.w061780.w811294 S (hT v α) (hunif α))
          (fun α => w883580.Cone.w784825 S (hT v α) (hunif α)) hp
        have hx : w381257 Finset.univ x = w497057 S (m + 1) (T v) Z (some u) := by
          simp only [x, w745081]
          rfl
        have hdl : ∀ α i, w020511 i (g α) E = fun ω => w786356 (u : ZMod p) (w471044 Z i ω) α := by
          intro α i
          funext ω
          simp [w020511, v957874, w517227, g, w846005, w786356, Matrix.mulVec, dotProduct, w471044, hE]
        have hb : ∀ α, ∀ i < m + 1, D.w173384 (γ α i) (w020511 i (g α) E) ∈ 𝒦 := by
          intro α i hi
          have h1 := hmem (Pi.single α (T v α i)) (fun k => by
            by_cases hk : k = α
            · subst hk
              simpa using w054073 v k i
            · simpa [Pi.single_eq_of_ne hk] using (w844983 (p := p))) i hi
          have hs : w111431 D (Pi.single α (T v α i)) (w471044 Z i) (some u) =
              D.w173384 (γ α i) (w020511 i (g α) E) := by
            rw [hdl]
            simp only [w111431]
            rw [w352282.w191323 (Finset.mem_univ α) (fun k _ hk => by
              rw [Pi.single_eq_of_ne hk, w006233]
              exact D.v665726 (hut i hi k))]
            simp [γ]
          rw [← hs]
          exact h1
        rw [← hx]
        have hc := w209780.w132189 (s := Finset.univ) (t := Finset.range (m + 1))
          (u := fun α i => D.w173384 (γ α i) (w020511 i (g α) E)) (fun α _ i hi => hb α i (Finset.mem_range.mp hi))
        rw [hc] at key
        convert key using 1
        simp only [w111431, γ, hdl]
    have w752278 : ∀ v ∈ N, w080701.w623087 (w075987 W (m + 1) E) (w497057 S (m + 1) (T v) Z (ℓ v) ⊞₂ y v)
        ((w381257 (Finset.range (m + 1)) fun j => w111431 D (fun i => T v i j) (w471044 Z j) (ℓ v)) ⊞₂ y v) := by
      intro v w573381
      refine (w885876 w339905 (w839498 v (ℓ v)) (hoff _ ((hy v w573381).v187697 w182151)) (w137697 v (ℓ v))
        (w578672 _ _)).2 ?_
      rw [w145035 w517611 (w854536 v (ℓ v)).1 (w854536 v (ℓ v)).2 (hy v w573381),
        w145035 w517611 (w328026 S (hT v) w512847 (ℓ v)) (w119199 S (hT v) w512847 (ℓ v)) (hy v w573381)]
    have w028350 : ∀ v ∈ N, w560912.w746031 (w075987 W (m + 1) E) w264715
        ((w381257 (Finset.range (m + 1)) fun j => w111431 D (fun i => T v i j) (w471044 Z j) (ℓ v)) ⊞₂ y v) :=
      fun v w573381 => w339905.w867545 (w839498 v (ℓ v)) (hoff _ ((hy v w573381).v187697 w182151))
    exact (w690612 w339905 N w028350 w752278 s).1

end w920300.w047857.w816737
