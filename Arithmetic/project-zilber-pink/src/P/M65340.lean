module
public import P.M47972
public import P.M63690
public import P.M30227
public import P.M03106
public import P.M20407
public import P.M44202
public import P.M34394
public import P.M47067
public import P.M49789

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580.w101841
open w357961 w357961.w080701 w357961.w903466 w883580

def w541049 {σ : Type} {P n : ℕ} (w654877 : w131897 → Fin n → σ → ZMod P) (α : σ) : w131897 → Fin n → ZMod P :=
  fun ω k => w654877 ω k α

def w788184 (w : w178017) {σ : Type} {q : σ → ℕ} (Ω v : σ → ℕ) {P n : ℕ} (S : ∀ α, (w131897 → ZMod (q α)) → w.A.M.F)
    (X : ∀ α, w131897 → ZMod (q α)) (w654877 : w131897 → Fin n → σ → ZMod P) (α : σ) : w.A.M.F :=
  (S α (X α) ⊞₂ (n : ℝ≥0) • w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) ⊞₂
    w851296 w.A.tow058570 (w541049 w654877 α)


theorem w748204 {Y : Type} [MulAction (↥w328301) Y] [MetricSpace Y] [w903466 Y] [v767560 Y]
    [IsIsometricSMul (↥w328301) Y] [SMulCommClass (↥w328301) ℝ≥0 Y] {Γ : Type} {Z : w131897 → Γ} {x y : Y}
    (hx : w080701.v050344 Z x) (hy : w080701.v050344 Z y) : w080701.v050344 Z (x ⊞₂ y) := by
  intro g hg
  rw [w497732, hx g hg, hy g hg]

theorem w780462 {Y : Type} [MulAction (↥w328301) Y] [MetricSpace Y] [w903466 Y] [v767560 Y]
    [IsIsometricSMul (↥w328301) Y] [SMulCommClass (↥w328301) ℝ≥0 Y] {Γ : Type} {Z : w131897 → Γ} {x : Y} (c : ℝ≥0)
    (hx : w080701.v050344 Z x) : w080701.v050344 Z (c • x) := by
  intro g hg
  rw [smul_comm, hx g hg]

theorem w306936 {Γ Δ : Type} (Z : w131897 → Γ) (f : Γ → Δ) : w704569 (f ∘ Z) Z := by
  intro ω ω' h
  simp only [Function.comp_apply, h]

theorem w794370 {Γ Δ : Type} (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z (v908891 Z Z') := by
  intro ω ω' h
  exact (Prod.ext_iff.mp h).1

theorem w827263 {Γ Δ : Type} (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z' (v908891 Z Z') := by
  intro ω ω' h
  exact (Prod.ext_iff.mp h).2

theorem w317975 {σ : Type} {Γ : σ → Type} (Z : ∀ α, w131897 → Γ α) (α : σ) :
    w704569 (Z α) (fun ω β => Z β ω) := by
  intro ω ω' h
  exact congrFun h α

theorem w667997 {Y : Type} [MetricSpace Y] [w903466 Y] [v767560 Y] {κ : Type} (c : ℝ≥0) (s : Finset κ)
    (u : κ → Y) : c • w381257 s u = w381257 s fun i => c • u i := by
  unfold w381257
  induction s.toList with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, w658576, ih]

theorem w591799 {σ : Type} [Fintype σ] [DecidableEq σ] {P n : ℕ} [NeZero P] {w654877 : w131897 → Fin n → σ → ZMod P}
    (hW : w369767 w654877) : w369767 fun ω α => w541049 w654877 α ω := by
  have := hW.comp (w546029 (Equiv.piComm fun (_ : Fin n) (_ : σ) => ZMod P))
  exact this

theorem w250815 {K : Type} [Field K] (W : w058570 K) {Γ : Type} {Z : w131897 → Γ} (h : Loc Z) :
    (w851296 W Z).v463997 = 0 := (W.w292090 (w437213 h)).1

variable (w : w178017) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

theorem w154686 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (w131897 → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, w369767 X → (S α X).v463997 = 0) {X : ∀ α, w131897 → ZMod (q α)} {P n : ℕ} [NeZero P]
    {w654877 : w131897 → Fin n → σ → ZMod P} (w300802 : w369767 (v908891 (fun ω α => X α ω) w654877)) :
    (w381257 Finset.univ (fun α => S α (X α)) ⊞₂
        (n : ℝ≥0) • w851296 w.A.tow058570 (fun ω α => w659160 (Ω α) (v α) (X α) ω)) ⊞₂ w851296 w.A.tow058570 w654877 =
      w381257 Finset.univ (w788184 w Ω v S X w654877) := by
  classical
  obtain ⟨w178899, w448513, hI⟩ := w250976.mp w300802
  obtain ⟨w111153, hXI⟩ := w834876.mp w178899
  have hB := w287373 w300802
  have w898405 : ∀ α, Loc (X α) := hXI.1
  have w118556 : ∀ α, w704569 (w659160 (Ω α) (v α) (X α)) (X α) := fun α =>
    w306936 (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have w833823 : ∀ α, Loc (w659160 (Ω α) (v α) (X α)) := fun α =>
    (w898405 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have w922893 : w380137 fun α => w659160 (Ω α) (v α) (X α) :=
    w908958 hXI fun α x => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨w841485, w694585⟩ := w834876.mp (w591799 w448513)
  have w737560 : w851296 w.A.tow058570 (fun ω α => w659160 (Ω α) (v α) (X α) ω) =
      w381257 Finset.univ fun α => w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α)) := by
    rw [← w231015 w.A.tow058570 w922893 w833823]
    simp only [w392675, Pi.one_apply, one_smul]
  have w102697 : w851296 w.A.tow058570 w654877 = w381257 Finset.univ fun α => w851296 w.A.tow058570 (w541049 w654877 α) := by
    have h := w231015 w.A.tow058570 w694585 w694585.1
    simp only [w392675, Pi.one_apply, one_smul] at h
    rw [h]
    refine w715882 ?_ ?_
    · intro ω ω' h
      funext k α
      exact congrFun (congrFun h α) k
    · intro ω ω' h
      funext α k
      exact congrFun (congrFun h k) α
  rw [w737560, w102697, w667997]
  have w773370 : ∀ α, w080701.v050344 (X α) (S α (X α)) := fun α => (hS α).v062926 (w111153 α)
  have w663476 : ∀ α, w080701.v050344 (X α) ((n : ℝ≥0) • w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) :=
    fun α => w780462 _ ((w866599 (w833823 α)).mono (w118556 α))
  have h1 := (w128442 w.A hXI (x := fun α => S α (X α))
    (x' := fun α => (n : ℝ≥0) • w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α)))
    (fun α => ⟨w773370 α, hS0 α _ (w111153 α)⟩)
    (fun α => ⟨w663476 α, by rw [w560912.w064075, w250815 _ (w833823 α), mul_zero]⟩)).2.2
  rw [h1]
  have h2 := (w128442 w.A hB
    (x := fun α => S α (X α) ⊞₂ (n : ℝ≥0) • w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α)))
    (x' := fun α => w851296 w.A.tow058570 (w541049 w654877 α))
    (fun α => ⟨(w748204 (w773370 α) (w663476 α)).mono (w794370 _ _), by
      rw [w560912.w115079, hS0 α _ (w111153 α), w560912.w064075, w250815 _ (w833823 α)]; simp⟩)
    (fun α => ⟨(w866599 (w694585.1 α)).mono (w827263 _ _), w250815 _ (w694585.1 α)⟩)).2.2
  rw [h2]
  rfl

theorem w892211 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (w131897 → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, w369767 X → (S α X).v463997 = 0) {X : ∀ α, w131897 → ZMod (q α)} {P n : ℕ} [NeZero P]
    {w654877 : w131897 → Fin n → σ → ZMod P} (w300802 : w369767 (v908891 (fun ω α => X α ω) w654877)) :
    w225675 (w381257 Finset.univ (w788184 w Ω v S X w654877)) ^ 2 = ∑ α, (w225675 (S α (X α)) ^ 2 + (n : ℝ) ^ 2 * Real.log (v α) +
      2 * n * w530770 (S α (X α)) (w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) + n * Real.log P) := by
  classical
  obtain ⟨w178899, w448513, hI⟩ := w250976.mp w300802
  obtain ⟨w111153, hXI⟩ := w834876.mp w178899
  have hB := w287373 w300802
  have w898405 : ∀ α, Loc (X α) := hXI.1
  have w118556 : ∀ α, w704569 (w659160 (Ω α) (v α) (X α)) (X α) := fun α =>
    w306936 (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have w833823 : ∀ α, Loc (w659160 (Ω α) (v α) (X α)) := fun α =>
    (w898405 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨w841485, w694585⟩ := w834876.mp (w591799 w448513)
  have w784762 : ∀ α, w704569 (w541049 w654877 α) w654877 := fun α ω ω' h => by
    funext k
    simp only [w541049, h]
  have w984921 : ∀ α, Indep (X α) (w541049 w654877 α) := fun α => hI.mono (w317975 X α) (w784762 α)
  have w773370 : ∀ α, w080701.v050344 (X α) (S α (X α)) := fun α => (hS α).v062926 (w111153 α)
  have w663476 : ∀ α, w080701.v050344 (X α) ((n : ℝ≥0) • w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) :=
    fun α => w780462 _ ((w866599 (w833823 α)).mono (w118556 α))
  have w465220 : ∀ α, w080701.v050344 (v908891 (X α) (w541049 w654877 α)) (w788184 w Ω v S X w654877 α) ∧
      (w788184 w Ω v S X w654877 α).v463997 = 0 := fun α =>
    ⟨w748204 ((w748204 (w773370 α) (w663476 α)).mono (w794370 _ _))
      ((w866599 (w694585.1 α)).mono (w827263 _ _)), by
      unfold w788184
      rw [w560912.w115079, w560912.w115079, hS0 α _ (w111153 α), w560912.w064075, w250815 _ (w833823 α),
        w250815 _ (w694585.1 α)]
      simp⟩
  have h := (w128442 w.A hB w465220 w465220).2.1
  rw [← w206583, h]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [w206583]
  unfold w788184
  have h0 := (w075432 (W := w.A.tow058570) (w984921 α) (w748204 (w773370 α) (w663476 α))).2
  have e1 : w225675 (w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) ^ 2 = Real.log (v α) := by
    rw [w761826 (w833823 α), w369767.H (w967186 (hq α) (w111153 α)), ZMod.card]
  have e2 : w225675 (w851296 w.A.tow058570 (w541049 w654877 α)) ^ 2 = n * Real.log P := by
    rw [w761826 (w694585.1 α), w369767.H (w841485 α), Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
      Real.log_pow]
  rw [w909958, w909958, h0, w889675, w659468]
  simp only [NNReal.coe_natCast]
  rw [mul_pow, e1, e2]
  ring

theorem w496003 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (w131897 → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, w369767 X → (S α X).v463997 = 0) {X : ∀ α, w131897 → ZMod (q α)} (P : Nat.Primes)
    {n : ℕ} {w654877 : w131897 → Fin n → σ → ZMod (P : ℕ)} (w300802 : w369767 (v908891 (fun ω α => X α ω) w654877)) {T τ σ₀ : ℝ}
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ) (w682388 : τ ≤ 1 / 4)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : w131897 → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ n * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (v156606 (X α) (κ ∘ Z)) ⊞₂ w851296 w.A.tow058570 Z) (S α (X α) ⊞₂ w851296 w.A.tow058570 Z) ≤ σ₀)
    (k : Fin n) (g : ↥w328301) (hg : (∀ α, w205776 g (X α) = v156606 (X α) fun ω => ((w654877 ω k α).val : ℤ)) ∧ w205776 g w654877 = w654877) :
    dist (g • w381257 Finset.univ (w788184 w Ω v S X w654877)) (w381257 Finset.univ (w788184 w Ω v S X w654877)) ≤
      √(Fintype.card σ : ℝ) * (σ₀ + n * (2 * w176568 (2 * τ) T)) := by
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  classical
  obtain ⟨w178899, w448513, hI⟩ := w250976.mp w300802
  obtain ⟨w111153, hXI⟩ := w834876.mp w178899
  have hB := w287373 w300802
  have w898405 : ∀ α, Loc (X α) := hXI.1
  have w118556 : ∀ α, w704569 (w659160 (Ω α) (v α) (X α)) (X α) := fun α =>
    w306936 (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have w833823 : ∀ α, Loc (w659160 (Ω α) (v α) (X α)) := fun α =>
    (w898405 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨w841485, w694585⟩ := w834876.mp (w591799 w448513)
  have w784762 : ∀ α, w704569 (w541049 w654877 α) w654877 := fun α ω ω' h => by
    funext k
    simp only [w541049, h]
  have w984921 : ∀ α, Indep (X α) (w541049 w654877 α) := fun α => hI.mono (w317975 X α) (w784762 α)
  have w773370 : ∀ α, w080701.v050344 (X α) (S α (X α)) := fun α => (hS α).v062926 (w111153 α)
  have w663476 : ∀ α, w080701.v050344 (X α) ((n : ℝ≥0) • w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) :=
    fun α => w780462 _ ((w866599 (w833823 α)).mono (w118556 α))
  have w465220 : ∀ α, w080701.v050344 (v908891 (X α) (w541049 w654877 α)) (w788184 w Ω v S X w654877 α) ∧
      (w788184 w Ω v S X w654877 α).v463997 = 0 := fun α =>
    ⟨w748204 ((w748204 (w773370 α) (w663476 α)).mono (w794370 _ _))
      ((w866599 (w694585.1 α)).mono (w827263 _ _)), by
      unfold w788184
      rw [w560912.w115079, w560912.w115079, hS0 α _ (w111153 α), w560912.w064075, w250815 _ (w833823 α),
        w250815 _ (w694585.1 α)]
      simp⟩
  set w847231 : σ → w131897 → ℤ := fun α ω => ((w654877 ω k α).val : ℤ) with w133151
  set c : ℝ := σ₀ + n * (2 * w176568 (2 * τ) T) with hc
  have w198414 : ∀ α, w205776 g (w541049 w654877 α) = w541049 w654877 α := fun α => by
    funext ω k
    have h := congrFun hg.2 ω
    simp only [w205776, w541049, Function.comp_apply] at h ⊢
    exact congrFun (congrFun h k) α
  have w704681 : ∀ α, Indep (X α) (w847231 α) := fun α =>
    (w984921 α).mono (fun _ _ h => h) (w306936 (w541049 w654877 α) fun c => ((c k).val : ℤ))
  have w346977 : ∀ α, w369767 (v156606 (X α) (w847231 α)) := fun α =>
    (Indep.w381272 (w111153 α) (w984921 α) fun c => Equiv.addRight ((((c k).val : ℤ)) : ZMod (q α))).1
  have w546221 : ∀ α, w704569 (v156606 (X α) (w847231 α)) (v908891 (X α) (w541049 w654877 α)) := fun α ω ω' h => by
    have h1 := (Prod.ext_iff.mp h).1
    have h2 := (Prod.ext_iff.mp h).2
    simp only [v156606, w847231] at h1 h2 ⊢
    rw [h1, show w654877 ω k α = w654877 ω' k α from congrFun h2 k]
  have w128546 : ∀ α, w704569 (w659160 (Ω α) (v α) (v156606 (X α) (w847231 α))) (v156606 (X α) (w847231 α)) := fun α =>
    w306936 _ fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have w609035 : ∀ α, Loc (v156606 (X α) (w847231 α)) := fun α => (hB.1 α).comp fun p : ZMod (q α) × (Fin n → ZMod P) =>
    p.1 + (((p.2 k).val : ℤ) : ZMod (q α))
  have w345467 : ∀ α, Loc (w659160 (Ω α) (v α) (v156606 (X α) (w847231 α))) := fun α =>
    (w609035 α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have hswap : ∀ α, w788184 w Ω v S X w654877 α = (S α (X α) ⊞₂ w851296 w.A.tow058570 (w541049 w654877 α)) ⊞₂
      (n : ℝ≥0) • w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α)) := fun α => by
    unfold w788184
    have h := (w408906 (W := w.A.tow058570) (w984921 α).symm (w386961 (w694585.1 α)) (w866599 (w694585.1 α))
      (w773370 α) (w663476 α)).2
    rw [w661912, h, w661912 (w851296 _ _)]
  have w098902 : ∀ α, g • w788184 w Ω v S X w654877 α = (S α (v156606 (X α) (w847231 α)) ⊞₂ w851296 w.A.tow058570 (w541049 w654877 α)) ⊞₂
      (n : ℝ≥0) • w851296 w.A.tow058570 (w659160 (Ω α) (v α) (v156606 (X α) (w847231 α))) := fun α => by
    have w624778 : w205776 g (w659160 (Ω α) (v α) (X α)) = w659160 (Ω α) (v α) (w205776 g (X α)) := rfl
    rw [hswap, w497732, w497732, smul_comm, w700113 g (w694585.1 α), w700113 g (w833823 α), w198414, hS α g (X α) (w111153 α), w624778,
      hg.1 α]
  have w716362 : ∀ α, w080701.v050344 (v908891 (X α) (w541049 w654877 α)) (g • w788184 w Ω v S X w654877 α) ∧
      (g • w788184 w Ω v S X w654877 α).v463997 = 0 := fun α => by
    rw [w098902]
    refine ⟨w748204 (w748204 (((hS α).v062926 (w346977 α)).mono (w546221 α))
      ((w866599 (w694585.1 α)).mono (w827263 _ _))) (w780462 _ (((w866599 (w345467 α)).mono (w128546 α)).mono
      (w546221 α))), ?_⟩
    rw [w560912.w115079, w560912.w115079, hS0 α _ (w346977 α), w560912.w064075, w250815 _ (w345467 α),
      w250815 _ (w694585.1 α)]
    simp
  have w313712 : ∀ α, dist (g • w788184 w Ω v S X w654877 α) (w788184 w Ω v S X w654877 α) ≤ c := fun α => by
    rw [w098902, hswap]
    have h1 : dist (S α (v156606 (X α) (w847231 α)) ⊞₂ w851296 w.A.tow058570 (w541049 w654877 α))
        (S α (X α) ⊞₂ w851296 w.A.tow058570 (w541049 w654877 α)) ≤ σ₀ :=
      hshift α (Fin n → ZMod P) (w541049 w654877 α) (fun c => ((c k).val : ℤ)) (w984921 α) (w694585.1 α)
        (le_of_eq (by rw [w369767.H (w841485 α), Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
          Real.log_pow]))
        (fun c => ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt (c k)⟩)
    have hpr : v780494 (fun ω => w659160 (Ω α) (v α) (v156606 (X α) (w847231 α)) ω ≠ w659160 (Ω α) (v α) (X α) ω) ≤ τ :=
      le_trans (w345515 (hq α) (w111153 α) (w704681 α) (B := ((P : ℕ) : ℝ))
        (fun ω => ⟨Int.natCast_nonneg _, by simp only [w847231, Int.cast_natCast]; exact_mod_cast ZMod.val_lt _⟩))
        (hτ α)
    have hP1 : 1 ≤ (P : ℕ) := P.2.one_lt.le
    have w976298 : 1 ≤ Ω α := Nat.pos_of_ne_zero fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
    have w008990 : (v α : ℝ) ≤ (P : ℕ) * q α := by
      have : v α ≤ q α := by rw [hq α]; exact Nat.le_mul_of_pos_left _ w976298
      exact_mod_cast le_trans this (Nat.le_mul_of_pos_left _ hP1)
    have w961853 : (0 : ℝ) < v α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    have w551961 : 0 ≤ τ := le_trans (by positivity) (hτ α)
    have w404670 : 0 ≤ T := le_trans (Real.log_nonneg (by
      have : (1 : ℝ) ≤ v α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))
      linarith)) (hT α)
    have w165435 : Real.log (Fintype.card (ZMod (v α))) ≤ T := by
      rw [ZMod.card]
      exact le_trans (Real.log_le_log w961853 w008990) (hT α)
    have h2 : dist (w851296 w.A.tow058570 (w659160 (Ω α) (v α) (v156606 (X α) (w847231 α))))
        (w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) ≤ 2 * w176568 τ T :=
      w545772 w.A.tow058570 (w345467 α) (w833823 α) hpr (by linarith) w165435
    have hmono : w176568 τ T ≤ w176568 (2 * τ) T := by
      unfold w176568
      apply Real.sqrt_le_sqrt
      have := Real.binEntropy_strictMonoOn.monotoneOn ⟨w551961, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith : τ ≤ 2 * τ)
      nlinarith
    calc _ ≤ dist (S α (v156606 (X α) (w847231 α)) ⊞₂ w851296 w.A.tow058570 (w541049 w654877 α))
          (S α (X α) ⊞₂ w851296 w.A.tow058570 (w541049 w654877 α)) +
          dist ((n : ℝ≥0) • w851296 w.A.tow058570 (w659160 (Ω α) (v α) (v156606 (X α) (w847231 α))))
            ((n : ℝ≥0) • w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) := w933315 _ _ _ _
      _ ≤ c := by
        rw [w903466.v039638, NNReal.coe_natCast]
        have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have := mul_le_mul_of_nonneg_left (le_trans h2 (by linarith : 2 * w176568 τ T ≤ 2 * w176568 (2 * τ) T)) w143865
        linarith
  have hd := (w128442 w.A hB w716362 w465220).1
  rw [w093033]
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · have : dist (w381257 Finset.univ fun α => g • w788184 w Ω v S X w654877 α) (w381257 Finset.univ (w788184 w Ω v S X w654877)) ^ 2
        = 0 := by rw [hd]; simp
    have h0 : dist (w381257 Finset.univ fun α => g • w788184 w Ω v S X w654877 α) (w381257 Finset.univ (w788184 w Ω v S X w654877))
        = 0 := (pow_eq_zero_iff two_ne_zero).mp this
    rw [h0, Fintype.card_eq_zero]
    simp
  · have hc0 : 0 ≤ c := le_trans dist_nonneg (w313712 α₀)
    have hsq : dist (w381257 Finset.univ fun α => g • w788184 w Ω v S X w654877 α) (w381257 Finset.univ (w788184 w Ω v S X w654877)) ^ 2
        ≤ (Fintype.card σ : ℝ) * c ^ 2 := by
      rw [hd]
      calc ∑ α, dist (g • w788184 w Ω v S X w654877 α) (w788184 w Ω v S X w654877 α) ^ 2 ≤ ∑ _α : σ, c ^ 2 :=
            Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (w313712 α) 2
        _ = (Fintype.card σ : ℝ) * c ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Real.sqrt_sq hc0, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.le_sqrt_of_sq_le hsq

end w883580.w101841
