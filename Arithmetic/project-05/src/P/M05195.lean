module
public import P.M59692
public import P.M34380
public import P.M07082

@[expose] public section

noncomputable section
namespace w387988.w430892.w939290
open MvPolynomial

theorem w965853 {E : Type} [Field E] (O : ValuationSubring E) (m : ℕ) :
    O.valuation (m : E) ≤ 1 :=
  (O.valuation_le_one_iff _).2 (natCast_mem O m)

theorem w511457 {E ι : Type} [Field E] [Fintype ι] (O : ValuationSubring E) {c h : ι → E}
    {γ : O.ValueGroup} (hc : ∀ i, c i ∈ O) (hh : ∀ i, O.valuation (h i) ≤ γ) :
    O.valuation (∑ i, c i * h i) ≤ γ :=
  O.valuation.map_sum_le fun i _ => by
    rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hc i))) (hh i)

theorem w736268 {E : Type} [Field E] (O : ValuationSubring E) {c h : E} {γ : O.ValueGroup}
    (hc : c ∈ O) (hh : O.valuation h ≤ γ) : O.valuation (c * h) ≤ γ := by
  rw [map_mul]
  exact le_trans (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hc)) hh

theorem w578776 {E : Type} [Field E] (O : ValuationSubring E) {p m : ℕ} (hp : p.Prime)
    (w710571 : O.valuation (p : E) < 1) (hm : ¬ p ∣ m) : O.valuation (m : E) = 1 := by
  refine le_antisymm (w965853 O m) (not_lt.1 fun hlt => ?_)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hm)))
  have hab' : (a : E) * (m : E) + (b : E) * (p : E) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → E) hab
  have hint : ∀ z : ℤ, O.valuation (z : E) ≤ 1 := fun z => (O.valuation_le_one_iff _).2 (intCast_mem O z)
  have : O.valuation (1 : E) < 1 := by
    rw [← hab']
    refine lt_of_le_of_lt (O.valuation.map_add _ _) (max_lt ?_ ?_) <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint a)) hlt
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint b)) w710571
  simp at this

theorem w913871 {E σ F : Type} [Field E] [Fintype σ] [CommRing F] [Algebra F E] (τ : E ≃ₐ[F] E)
    (q : MvPolynomial σ E) (hq : ∀ m, τ (q.coeff m) = q.coeff m) (x : σ → E) :
    eval (fun i => τ (x i)) q = τ (eval x q) := by
  simp only [MvPolynomial.eval_eq, map_sum, map_mul, map_prod, map_pow, hq]

structure v775962 (S : w192698) (O : ValuationSubring S.E) extends w289150 S O where
  n : ℕ
  f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E
  S₀ : AddSubgroup (S.G.v294081 S.E)
  G₀ : AddSubgroup (S.G.v294081 S.E)
  n_ne_zero : n ≠ 0
  w972346 : ∀ l, eval e (f l) = e l
  coeff_mem : ∀ l m, (f l).coeff m ∈ O
  le : S₀ ≤ G₀
  retract : ∀ p ∈ G₀, ∀ x, p.v753664 x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.v294081 S.E,
    p'.v753664 (fun l => eval x (f l)) ∧ p' - n • p ∈ S₀ ∧ ∀ s ∈ S₀, ∀ y, (p + s).v753664 y → y o = 1 →
      eval y (f o) ≠ 0 → p'.v753664 fun l => eval y (f l)

namespace v775962
variable {S : w192698} {O : ValuationSubring S.E} (R : v775962 S O)

def w255389 (l : Fin (S.r + 1)) : Fin (S.r + 1) → S.E :=
  (w243722 O (R.f l) (R.coeff_mem l) R.e R.integral).choose

theorem w102092 (l i : Fin (S.r + 1)) : R.w255389 l i ∈ O :=
  (w243722 O (R.f l) (R.coeff_mem l) R.e R.integral).choose_spec.1 i

def v957874 (l i : Fin (S.r + 1)) : S.E := R.w255389 l i - R.e l * R.w255389 R.o i

theorem w568194 (l i : Fin (S.r + 1)) : R.v957874 l i ∈ O :=
  sub_mem (R.w102092 l i) (mul_mem (R.integral l) (R.w102092 R.o i))

def v034202 (X : S.G.v294081 S.E) : S.G.v294081 S.E :=
  open Classical in
  if h : ∃ Y : S.G.v294081 S.E, Y.v753664 fun l => eval (R.v812463 X) (R.f l) then h.choose else 0

def w938749 (X : S.G.v294081 S.E) : O.ValueGroup := R.size (R.v034202 X)

theorem approx {X : S.G.v294081 S.E} (hX : R.v721114 X) (l : Fin (S.r + 1)) :
    O.valuation (eval (R.v812463 X) (R.f l) - R.e l - ∑ i, R.w255389 l i * (R.v812463 X i - R.e i)) ≤
      R.size X * R.size X := by
  have h := (w243722 O (R.f l) (R.coeff_mem l) R.e R.integral).choose_spec.2 (R.size X)
    (R.v812463 X - R.e) hX.w689032.le ((R.w061531 _ _).1 le_rfl)
  simpa [w255389, R.w972346] using h

theorem w594458 {X : S.G.v294081 S.E} (hX : R.v721114 X) (l : Fin (S.r + 1)) :
    O.valuation (eval (R.v812463 X) (R.f l) - R.e l) ≤ R.size X := by
  have h1 := le_trans (R.approx hX l) (mul_le_of_le_one_left' hX.w689032.le)
  have h2 := w511457 O (R.w102092 l) ((R.w061531 X _).1 le_rfl)
  simpa using O.valuation.map_add_le h1 h2

theorem w887645 {X : S.G.v294081 S.E} (hX : R.v721114 X) :
    O.valuation (eval (R.v812463 X) (R.f R.o) - 1) ≤ R.size X := by
  simpa [R.w821796.2.1] using R.w594458 hX R.o

theorem w739898 {X : S.G.v294081 S.E} (hX : R.v721114 X) :
    O.valuation (eval (R.v812463 X) (R.f R.o)) = 1 := by
  have h := lt_of_le_of_lt (R.w887645 hX) hX.w689032
  rw [← map_one O.valuation] at h ⊢
  exact Valuation.map_eq_of_sub_lt _ h

theorem w909357 {X : S.G.v294081 S.E} (hX : R.v721114 X) : eval (R.v812463 X) (R.f R.o) ≠ 0 := by
  intro h
  have := R.w739898 hX
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem w623577 {X Y : S.G.v294081 S.E} (hY : Y.v753664 fun l => eval (R.v812463 X) (R.f l)) : R.v034202 X = Y := by
  have h : ∃ Y : S.G.v294081 S.E, Y.v753664 fun l => eval (R.v812463 X) (R.f l) := ⟨Y, hY⟩
  rw [v034202, dif_pos h]
  exact w473788.v294081.v753664.ext h.choose_spec hY

theorem w520605 {X : S.G.v294081 S.E} (hX : R.v721114 X) (hG : X ∈ R.G₀) :
    (R.v034202 X).v753664 (fun l => eval (R.v812463 X) (R.f l)) ∧ R.v034202 X - R.n • X ∈ R.S₀ := by
  obtain ⟨p', hp', hsub, -⟩ := R.retract X hG _ hX.w994966.1 hX.w994966.2 (R.w909357 hX)
  rw [R.w623577 hp']
  exact ⟨hp', hsub⟩

theorem w729154 {X X' : S.G.v294081 S.E} (hX : R.v721114 X) (hG : X ∈ R.G₀) (hX' : R.v721114 X')
    (hs : X' - X ∈ R.S₀) : R.v034202 X' = R.v034202 X := by
  obtain ⟨p', hp', -, hinv⟩ := R.retract X hG _ hX.w994966.1 hX.w994966.2 (R.w909357 hX)
  have h := hinv (X' - X) hs (R.v812463 X') (by simpa using hX'.w994966.1) hX'.w994966.2 (R.w909357 hX')
  rw [R.w623577 hp', R.w623577 h]

theorem w056637 {X : S.G.v294081 S.E} (hX : R.v721114 X) (hG : X ∈ R.G₀) :
    (R.v034202 X).v753664 (R.v812463 (R.v034202 X)) ∧ R.v812463 (R.v034202 X) R.o = 1 ∧
      R.v812463 (R.v034202 X) = fun l => (eval (R.v812463 X) (R.f R.o))⁻¹ * eval (R.v812463 X) (R.f l) := by
  have w713276 := R.w909357 hX
  have hh := (R.w520605 hX hG).1.smul (inv_ne_zero w713276)
  have ho : ((eval (R.v812463 X) (R.f R.o))⁻¹ • fun l => eval (R.v812463 X) (R.f l)) R.o = 1 := by
    simp [w713276]
  have hc := R.w053504 hh ho
  refine ⟨hc ▸ hh, hc ▸ ho, ?_⟩
  rw [hc]
  rfl

theorem w094615 {X : S.G.v294081 S.E} (hX : R.v721114 X) (hG : X ∈ R.G₀) (l : Fin (S.r + 1)) :
    O.valuation (R.v812463 (R.v034202 X) l - R.e l - ∑ i, R.v957874 l i * (R.v812463 X i - R.e i)) ≤
      R.size X * R.size X := by
  have w713276 := R.w909357 hX
  have hvo := R.w739898 hX
  set γ := R.size X
  set w590779 := eval (R.v812463 X) (R.f R.o)
  set w559729 := eval (R.v812463 X) (R.f l)
  set al := ∑ i, R.w255389 l i * (R.v812463 X i - R.e i)
  set w460306 := ∑ i, R.w255389 R.o i * (R.v812463 X i - R.e i)
  have hγ : γ ≤ 1 := hX.w689032.le
  have w083891 : γ * γ ≤ γ := mul_le_of_le_one_left' hγ
  have w573582 : O.valuation (w559729 - R.e l - al) ≤ γ * γ := R.approx hX l
  have hro : O.valuation (w590779 - 1 - w460306) ≤ γ * γ := by simpa [R.w821796.2.1] using R.approx hX R.o
  have w789970 : O.valuation al ≤ γ := w511457 O (R.w102092 l) ((R.w061531 X _).1 le_rfl)
  have hao : O.valuation w460306 ≤ γ := w511457 O (R.w102092 R.o) ((R.w061531 X _).1 le_rfl)
  have w101707 : O.valuation (w590779 - 1) ≤ γ := R.w887645 hX
  have hsum : ∑ i, R.v957874 l i * (R.v812463 X i - R.e i) = al - R.e l * w460306 := by
    show ∑ i, (R.w255389 l i - R.e l * R.w255389 R.o i) * (R.v812463 X i - R.e i) =
      ∑ i, R.w255389 l i * (R.v812463 X i - R.e i) - R.e l * ∑ i, R.w255389 R.o i * (R.v812463 X i - R.e i)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have key : R.v812463 (R.v034202 X) l - R.e l - ∑ i, R.v957874 l i * (R.v812463 X i - R.e i) =
      w590779⁻¹ * ((w559729 - R.e l - al) - R.e l * (w590779 - 1 - w460306) - (al - R.e l * w460306) * (w590779 - 1)) := by
    rw [hsum, (R.w056637 hX hG).2.2]
    have hinv : w590779⁻¹ * w590779 = 1 := inv_mul_cancel₀ w713276
    dsimp only
    linear_combination (R.e l + al - R.e l * w460306) * hinv
  rw [key, map_mul, map_inv₀, hvo, inv_one, one_mul]
  refine O.valuation.map_sub_le (O.valuation.map_sub_le w573582 (w736268 O (R.integral l) hro)) ?_
  rw [map_mul]
  exact mul_le_mul' (O.valuation.map_sub_le w789970 (w736268 O (R.integral l) hao)) w101707

theorem w399480 {X : S.G.v294081 S.E} (hX : R.v721114 X) (hG : X ∈ R.G₀) :
    R.v721114 (R.v034202 X) ∧ R.size (R.v034202 X) ≤ R.size X := by
  have hle : ∀ l, O.valuation (R.v812463 (R.v034202 X) l - R.e l) ≤ R.size X := fun l => by
    have h1 := le_trans (R.w094615 hX hG l) (mul_le_of_le_one_left' hX.w689032.le)
    have h2 := w511457 O (R.w568194 l) ((R.w061531 X _).1 le_rfl)
    simpa using O.valuation.map_add_le h1 h2
  have hc := R.w056637 hX hG
  exact ⟨⟨_, hc.1, hc.2.1, fun l => lt_of_le_of_lt (hle l) hX.w689032⟩, (R.w061531 _ _).2 hle⟩

theorem w538607 {X : S.G.v294081 S.E} (hX : R.v721114 X) (hG : X ∈ R.G₀) : R.v034202 X ∈ R.G₀ := by
  have h := R.le (R.w520605 hX hG).2
  simpa using R.G₀.add_mem h (R.G₀.nsmul_mem hG R.n)

theorem w151815 : R.v034202 0 = 0 := by
  apply R.w623577
  rw [w289150.w568914]
  simpa [R.w972346] using R.w611990

theorem w404466 : R.w938749 0 = 0 := by
  rw [w938749, w151815, w289150.v247258]

theorem w250139 {X : S.G.v294081 S.E} (hX : R.v721114 X) (hG : X ∈ R.G₀) : R.w938749 X ≤ R.size X :=
  (R.w399480 hX hG).2

theorem w214794 (τ : S.E ≃ₐ[S.k] S.E) {Y : S.G.v294081 S.E} {y} (hY : Y.v753664 y) (hy : y R.o = 1) :
    R.v812463 (S.v089970 τ Y) = fun l => τ (y l) :=
  R.w053504 (S.G.w508735 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hY) (by simp [hy])

theorem w807771 (τ : S.E ≃ₐ[S.k] S.E) (hτ : ∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) {X : S.G.v294081 S.E}
    (hX : R.v721114 X) (hG : X ∈ R.G₀) (hs : S.v089970 τ X - X ∈ R.S₀) : S.v089970 τ (R.v034202 X) = R.v034202 X := by
  obtain ⟨p', hp', -, hinv⟩ := R.retract X hG _ hX.w994966.1 hX.w994966.2 (R.w909357 hX)
  have w551961 : (S.v089970 τ X).v753664 fun l => τ (R.v812463 X l) :=
    S.G.w508735 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hX.w994966.1
  have w886642 : (X + (S.v089970 τ X - X)).v753664 fun l => τ (R.v812463 X l) := by
    simpa using w551961
  have ho : (fun l => τ (R.v812463 X l)) R.o = 1 := by simp [hX.w994966.2]
  have hfo : eval (fun l => τ (R.v812463 X l)) (R.f R.o) ≠ 0 := by
    rw [w913871 τ _ (hτ R.o)]
    exact (map_ne_zero τ).2 (R.w909357 hX)
  have h := hinv _ hs _ w886642 ho hfo
  simp only [w913871 τ _ (hτ _)] at h
  rw [R.w623577 hp']
  exact w473788.v294081.v753664.ext (S.G.w508735 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hp') h

theorem w928693 (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    {X : S.G.v294081 S.E} (hX : R.v721114 X) (hG : X ∈ R.G₀) (hs : ∀ τ ∈ I, S.v089970 τ X - X ∈ R.S₀) :
    ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = R.w938749 X := by
  obtain ⟨l, hl⟩ := R.w318877 (R.v034202 X)
  have hc := R.w056637 hX hG
  refine ⟨R.v812463 (R.v034202 X) l - R.e l, fun τ hτ => ?_, hl.symm⟩
  have h := R.w214794 τ hc.1 hc.2.1
  rw [R.w807771 τ (hI τ hτ).1 hX hG (hs τ hτ)] at h
  rw [map_sub, (hI τ hτ).2 l, ← congrFun h l]

theorem w378376 {X : S.G.v294081 S.E} (hX : R.v721114 X) (hG : X ∈ R.G₀) :
    R.v034202 (R.n • X) = R.v034202 (R.v034202 X) := by
  refine R.w729154 (R.w399480 hX hG).1 (R.w538607 hX hG) (w289150.v721114.v246168 _ hX R.n).1 ?_
  rw [← neg_sub]
  exact R.S₀.neg_mem (R.w520605 hX hG).2

theorem w976072 {X : S.G.v294081 S.E} (hX : R.v721114 X) (hG : X ∈ R.G₀) : R.w938749 (R.n • X) ≤ R.w938749 X := by
  rw [w938749, w938749, R.w378376 hX hG]
  exact (R.w399480 (R.w399480 hX hG).1 (R.w538607 hX hG)).2

theorem w870165 {X : S.G.v294081 S.E} (hX : R.v721114 X) (hG : X ∈ R.G₀) {j : ℕ} (hj : j ≠ 0)
    (hper : (R.n ^ j) • X = X) : R.w938749 (R.n • X) = R.w938749 X := by
  have hk : ∀ k (Y : S.G.v294081 S.E), R.v721114 Y → Y ∈ R.G₀ → R.w938749 ((R.n ^ k) • Y) ≤ R.w938749 Y := by
    intro k
    induction k with
    | zero => intro Y _ _; simp
    | succ k ih =>
      intro Y hY w937673
      rw [pow_succ, ← smul_smul]
      exact le_trans (ih _ (w289150.v721114.v246168 _ hY R.n).1 (R.G₀.nsmul_mem w937673 _)) (R.w976072 hY w937673)
  refine le_antisymm (R.w976072 hX hG) ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have h := hk i _ (w289150.v721114.v246168 _ hX R.n).1 (R.G₀.nsmul_mem hG _)
  rwa [smul_smul, ← pow_succ, hper] at h

theorem w497420 {X : S.G.v294081 S.E} (hX : R.v721114 X) (hG : X ∈ R.G₀) (p : ℕ) :
    R.v034202 (R.n • p • X) = R.v034202 (p • R.v034202 X) := by
  refine R.w729154 (w289150.v721114.v246168 _ (R.w399480 hX hG).1 p).1 (R.G₀.nsmul_mem (R.w538607 hX hG) _)
    (w289150.v721114.v246168 _ (w289150.v721114.v246168 _ hX p).1 R.n).1 ?_
  rw [smul_comm, ← nsmul_sub, ← neg_sub]
  exact R.S₀.nsmul_mem (R.S₀.neg_mem (R.w520605 hX hG).2) _

theorem w638253 {X : S.G.v294081 S.E} (hX : R.v721114 X) (hG : X ∈ R.G₀) (p : ℕ) :
    R.w938749 (R.n • p • X) ≤ max (O.valuation (p : S.E)) (R.w938749 X) * R.w938749 X := by
  have hQ := (R.w399480 hX hG).1
  rw [w938749, R.w497420 hX hG p]
  exact le_trans (R.w399480 (w289150.v721114.v246168 _ hQ p).1 (R.G₀.nsmul_mem (R.w538607 hX hG) _)).2 (w289150.v721114.w696467 _ hQ p)

theorem w430577 {X : S.G.v294081 S.E} (hX : R.v721114 X) (hG : X ∈ R.G₀) (p : ℕ)
    (hn : R.w938749 (R.n • X) = R.w938749 X) (hp : R.w938749 X < O.valuation (p : S.E)) :
    O.valuation (p : S.E) * R.w938749 X ≤ R.w938749 (R.n • p • X) := by
  set γ := R.w938749 X with w228540
  rcases eq_or_ne γ 0 with h0 | h0
  · rw [h0, mul_zero]; exact zero_le'
  set Q := R.v034202 X
  have hQ := (R.w399480 hX hG).1
  have w180066 := R.w538607 hX hG
  have hpQ := (w289150.v721114.v246168 _ hQ p).1
  have w074999 := R.G₀.nsmul_mem w180066 p
  have w591162 : γ ≤ 1 := hQ.w689032.le
  have w240261 : R.size (p • Q) ≤ γ := le_trans (w289150.v721114.w696467 _ hQ p)
    (mul_le_of_le_one_left' (max_le (w965853 O p) w591162))
  have w552804 : R.size (R.v034202 Q) = γ := by rw [← hn, w938749, R.w378376 hX hG]
  obtain ⟨l, hl⟩ := R.w318877 (R.v034202 Q)
  have h1 := (w289150.v721114.v246168 _ hQ p).2
  have h2 := le_trans (R.w094615 hpQ w074999 l) (mul_le_mul' w240261 w240261)
  have h3 := R.w094615 hQ w180066 l
  have hmid : O.valuation (∑ i, R.v957874 l i * (R.v812463 (p • Q) i - R.e i - p * (R.v812463 Q i - R.e i))) ≤ γ * γ :=
    w511457 O (R.w568194 l) h1
  have w759487 : R.v812463 (R.v034202 (p • Q)) l - R.e l - p * (R.v812463 (R.v034202 Q) l - R.e l) =
      (R.v812463 (R.v034202 (p • Q)) l - R.e l - ∑ i, R.v957874 l i * (R.v812463 (p • Q) i - R.e i)) +
      ∑ i, R.v957874 l i * (R.v812463 (p • Q) i - R.e i - p * (R.v812463 Q i - R.e i)) -
      p * (R.v812463 (R.v034202 Q) l - R.e l - ∑ i, R.v957874 l i * (R.v812463 Q i - R.e i)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  have w740289 : O.valuation (R.v812463 (R.v034202 (p • Q)) l - R.e l - p * (R.v812463 (R.v034202 Q) l - R.e l)) ≤ γ * γ := by
    rw [w759487]
    exact O.valuation.map_sub_le (O.valuation.map_add_le h2 hmid)
      (w736268 O (natCast_mem O p) h3)
  have w619423 : O.valuation ((p : S.E) * (R.v812463 (R.v034202 Q) l - R.e l)) = O.valuation (p : S.E) * γ := by
    rw [map_mul, ← hl, w552804]
  have hlt : γ * γ < O.valuation (p : S.E) * γ := mul_lt_mul_of_pos_right hp (zero_lt_iff.2 h0)
  have heq := Valuation.map_eq_of_sub_lt _ (lt_of_le_of_lt w740289 (w619423 ▸ hlt))
  rw [w938749, R.w497420 hX hG p, ← w619423, ← heq]
  exact Finset.le_sup' (fun l => O.valuation (R.v812463 (R.v034202 (p • Q)) l - R.e l)) (Finset.mem_univ l)

end v775962

theorem v799644 {Γ : Type} [LinearOrder Γ] [Zero Γ] (V : ℕ → Γ) (A : Set Γ) (hA : A.Finite)
    (hmem : ∀ i, V i ≠ 0 → V i ∈ A) (w554030 : ∀ i, V i ≠ 0 → V (i + 1) < V i)
    (hz : ∀ i, V i = 0 → V (i + 1) = 0) : V hA.toFinset.card = 0 := by
  classical
  by_contra hK
  set K := hA.toFinset.card
  have w713276 : ∀ i ≤ K, V i ≠ 0 := by
    intro i hi h0
    apply hK
    have h : ∀ k, V (i + k) = 0 := fun k => by
      induction k with
      | zero => exact h0
      | succ k ih => exact hz _ ih
    simpa [Nat.add_sub_cancel' hi] using h (K - i)
  have hanti : ∀ i j, i < j → j ≤ K → V j < V i := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
      · exact lt_trans (w554030 j (w713276 j (by omega))) (ih h (by omega))
      · subst h; exact w554030 i (w713276 i (by omega))
  have hinj : Set.InjOn V (Finset.range (K + 1) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hij'
    rcases lt_or_gt_of_ne hij' with h | h
    · exact (hanti i j h (by omega)).ne hij.symm
    · exact (hanti j i h (by omega)).ne hij
  have hcard := Finset.card_le_card_of_injOn V (s := Finset.range (K + 1)) (t := hA.toFinset)
    (by intro i hi; exact hA.mem_toFinset.2 (hmem i (w713276 i (by simp at hi; omega)))) hinj
  simp only [Finset.card_range] at hcard
  omega

theorem v775962.v983619 {S : w192698} {O : ValuationSubring S.E} (R : v775962 S O)
    (hunit : O.valuation (R.n : S.E) = 1) (p : ℕ) (hp : p.Prime) (w710571 : O.valuation (p : S.E) < 1)
    (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (w794032 : w402338 O p I) : ∃ K : ℕ, ∀ (w : S.G.v294081 S.E) (a : ℕ), w ∈ R.G₀ → R.v721114 w → p ^ a • w = 0 →
      (∀ τ ∈ I, S.v089970 τ w - w ∈ R.S₀) → (R.n * p ^ K) • w ∈ R.S₀ := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  refine ⟨w794032.toFinset.card, ?_⟩
  intro w a hG hw hpa hτ
  have hpn : ¬ p ∣ R.n := by
    rintro ⟨t, ht⟩
    have h : O.valuation (R.n : S.E) < 1 := by
      rw [ht, Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (w965853 O t)) w710571
    rw [hunit] at h
    exact lt_irrefl _ h
  set X : ℕ → S.G.v294081 S.E := fun i => p ^ i • w with w836095
  have w162600 : ∀ i, X i ∈ R.G₀ := fun i => R.G₀.nsmul_mem hG _
  have hXs : ∀ i, R.v721114 (X i) := fun i => (w289150.v721114.v246168 _ hw _).1
  have w537674 : ∀ i, X (i + 1) = p • X i := fun i => by
    simp only [w836095, pow_succ, smul_smul, mul_comm]
  have w041117 : ∀ i, ∀ τ ∈ I, S.v089970 τ (X i) - X i ∈ R.S₀ := fun i τ w517240 => by
    simp only [w836095, map_nsmul, ← nsmul_sub]
    exact R.S₀.nsmul_mem (hτ τ w517240) _
  obtain ⟨t, ht⟩ : p ^ a ∣ R.n ^ (p ^ a).totient - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ R.n_ne_zero))).1
      (Nat.ModEq.pow_totient (Nat.Coprime.pow_right a
        (Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hpn)))).symm
  have hj : (p ^ a).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hp.pos a)).ne'
  have hper : ∀ i, (R.n ^ (p ^ a).totient) • X i = X i := fun i => by
    have h1 : R.n ^ (p ^ a).totient = p ^ a * t + 1 := by
      have := Nat.one_le_iff_ne_zero.2 (pow_ne_zero (p ^ a).totient R.n_ne_zero)
      omega
    rw [h1, add_nsmul, one_nsmul, mul_comm, ← smul_smul, w836095]
    simp only [smul_comm (p ^ a) (p ^ i) w, hpa, smul_zero, zero_add]
  set V : ℕ → O.ValueGroup := fun i => R.w938749 (X i) with w885043
  have hn : ∀ i, R.w938749 (R.n • X i) = R.w938749 (X i) := fun i => R.w870165 (hXs i) (w162600 i) hj (hper i)
  have w424931 : ∀ i, V (i + 1) ≤ max (O.valuation (p : S.E)) (V i) * V i := fun i => by
    have h := R.w638253 (hXs i) (w162600 i) p
    rw [← w537674, hn (i + 1)] at h
    exact h
  have w242314 : ∀ i, V i < 1 := fun i => lt_of_le_of_lt (R.w250139 (hXs i) (w162600 i)) (hXs i).w689032
  have w554030 : ∀ i, V i ≠ 0 → V (i + 1) < V i := fun i h0 =>
    lt_of_le_of_lt (w424931 i) (by
      simpa using mul_lt_mul_of_pos_right (max_lt w710571 (w242314 i)) (zero_lt_iff.2 h0))
  have hz : ∀ i, V i = 0 → V (i + 1) = 0 := fun i h0 =>
    le_antisymm (by simpa [h0] using w424931 i) zero_le'
  have w890221 : ∀ i, a ≤ i → V i = 0 := fun i hi => by
    have w966046 : X i = 0 := by
      simp only [w836095]
      rw [show p ^ i = p ^ (i - a) * p ^ a by rw [← pow_add, Nat.sub_add_cancel hi], ← smul_smul, hpa,
        smul_zero]
    simp only [w885043, w966046, R.w404466]
  have w155991 : O.valuation (p : S.E) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact_mod_cast hp.ne_zero
  have w800715 : ∀ i, V i ≠ 0 → O.valuation (p : S.E) ≤ V i := by
    intro i h0
    by_contra hcon
    push_neg at hcon
    have key : ∀ k, V (i + k) ≠ 0 ∧ V (i + k) < O.valuation (p : S.E) := by
      intro k
      induction k with
      | zero => exact ⟨h0, hcon⟩
      | succ k ih =>
        have hl := R.w430577 (hXs (i + k)) (w162600 (i + k)) p (hn (i + k)) ih.2
        rw [← w537674, hn (i + k + 1)] at hl
        refine ⟨fun w333658 => ?_, lt_trans (w554030 _ ih.1) ih.2⟩
        have : O.valuation (p : S.E) * V (i + k) = 0 := le_antisymm (w333658 ▸ hl) zero_le'
        rcases mul_eq_zero.1 this with h | h
        · exact w155991 h
        · exact ih.1 h
    exact (key a).1 (w890221 (i + a) (by omega))
  have hmem : ∀ i, V i ≠ 0 → V i ∈ {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧
      ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ} := fun i h0 =>
    ⟨w800715 i h0, (w242314 i).le, R.w928693 I hI (hXs i) (w162600 i) (w041117 i)⟩
  have hK := v799644 V _ w794032 hmem w554030 hz
  set K := w794032.toFinset.card
  have hps := R.w399480 (hXs K) (w162600 K)
  have h0 : R.v034202 (X K) = 0 := w289150.v721114.w378058 _ hps.1 hK
  have h := (R.w520605 (hXs K) (w162600 K)).2
  rw [h0, zero_sub, neg_mem_iff] at h
  rw [← smul_smul]
  exact h

end w939290

open w939290 in
theorem w824233 : w939290 := by
  intro hComp w909901 w760458 w388331 w820612 S K _ _ _ _ P hP
  classical
  obtain ⟨S₀, w209012⟩ := hComp S (S.w885065 P) (w909901 S K P hP).1
  obtain ⟨G₀, hG₀⟩ := hComp S ⊤ fun _ _ => trivial
  obtain ⟨o, e, he, w340674⟩ := w473788.v294081.w940428 S.homogeneous (0 : S.G.v294081 S.E)
  obtain ⟨n, f, hn, hfe, hf⟩ := w760458 S K P hP S₀ G₀ w209012 hG₀ o e he w340674
  let B : Finset S.E := (Finset.univ.biUnion fun l => (f l).support.image (f l).coeff) ∪ Finset.univ.image e
  refine ⟨IntermediateField.adjoin S.k (B : Set S.E), insert ((n : S.E)⁻¹) B, ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  intro O w926297 hT p hp w710571 I hI w794032
  have hB : ∀ b ∈ B, b ∈ O := fun b hb => hT b (Finset.mem_insert_of_mem hb)
  have w578394 : ∀ l, e l ∈ O := fun l =>
    hB _ (Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)))
  have hcoeff : ∀ l m, (f l).coeff m ∈ O := by
    intro l m
    by_cases hm : m ∈ (f l).support
    · exact hB _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩))
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      exact zero_mem O
  haveI := hG₀.2.1
  haveI := w209012.2.1
  set w043592 := (G₀.addSubgroupOf ⊤).index
  set n₀ := (S₀.addSubgroupOf (S.w885065 P)).index
  have w396298 : w043592 ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have hn₀ : n₀ ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have w723505 : ∀ x, w043592 • x ∈ G₀ := fun x => by
    have h := AddSubgroup.nsmul_index_mem (G₀.addSubgroupOf ⊤) ⟨x, trivial⟩
    rwa [AddSubgroup.mem_addSubgroupOf] at h
  have w898539 : ∀ x ∈ S.w885065 P, n₀ • x ∈ S₀ := fun x hx => by
    have h := AddSubgroup.nsmul_index_mem (S₀.addSubgroupOf (S.w885065 P)) ⟨x, hx⟩
    rwa [AddSubgroup.mem_addSubgroupOf] at h
  have hle : S₀ ≤ G₀ := fun s hs => by
    obtain ⟨s', -, rfl⟩ := w209012.2.2.1 w043592 w396298 s hs
    exact w723505 s'
  have hunit : O.valuation (n : S.E) = 1 := by
    haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
    have w143865 : O.valuation (n : S.E) ≠ 0 := by
      rw [Ne, map_eq_zero]
      exact_mod_cast hn
    have hinv : O.valuation ((n : S.E)⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (hT _ (Finset.mem_insert_self _ _))
    rw [map_inv₀] at hinv
    exact le_antisymm (w965853 O n) ((inv_le_one₀ (zero_lt_iff.2 w143865)).1 hinv)
  let C : w289150 S O :=
    { o, e, w821796 := he, w611990 := w340674, integral := w578394, add := (w820612 S O w926297).1 o e he w340674 w578394 }
  let R : v775962 S O :=
    { C with n, f, S₀, G₀, n_ne_zero := hn, w972346 := hfe, coeff_mem := hcoeff, le := hle, retract := hf }
  have hfix : ∀ τ ∈ I, ∀ b ∈ B, τ b = b := fun τ hτ b hb =>
    (mem_fixingSubgroup_iff _).1 (hI τ hτ).1 b (IntermediateField.subset_adjoin _ _ hb)
  have hI' : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l := by
    intro τ hτ
    refine ⟨fun l m => ?_, fun l => hfix τ hτ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)))⟩
    by_cases hm : m ∈ (f l).support
    · exact hfix τ hτ _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩))
    · change τ ((f l).coeff m) = (f l).coeff m
      rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]
  obtain ⟨w702044, hK⟩ := R.v983619 hunit p hp w710571 I hI' w794032
  obtain ⟨H, H₁, -, hH₁, -⟩ := w388331 S O w926297
  refine ⟨n * p ^ w702044 * (n₀ * w043592), mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ hp.ne_zero)) (mul_ne_zero hn₀ w396298), ?_⟩
  intro u hu hcong w210116
  set w := (n₀ * w043592) • u with hw
  have hwG : w ∈ G₀ := by
    rw [hw, show (n₀ * w043592) • u = w043592 • n₀ • u by rw [smul_smul, Nat.mul_comm w043592 n₀]]
    exact w723505 _
  have hus : R.v721114 u := w289150.w932668 C hcong
  have hws : R.v721114 w := (w289150.v721114.v246168 _ hus _).1
  have hm0 : addOrderOf u ≠ 0 := hu.addOrderOf_pos.ne'
  obtain ⟨a, m', w392499, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
  have hpa : p ^ a • w = 0 := by
    have hy : p ^ a • w ∈ H₁ := H₁.nsmul_mem (H₁.nsmul_mem ((hH₁ u).2 hcong) _) _
    have w496253 : m' • p ^ a • w = 0 := by
      have h0 := addOrderOf_nsmul_eq_zero u
      rw [hm] at h0
      rw [hw, smul_smul, smul_smul, show m' * p ^ a * (n₀ * w043592) = (n₀ * w043592) * (p ^ a * m') by ring, ← smul_smul,
        h0, smul_zero]
    exact (w820612 S O w926297).2 _ m' ((hH₁ _).1 hy) (w578776 O hp w710571 w392499) w496253
  have w635425 : ∀ τ ∈ I, S.v089970 τ w - w ∈ S₀ := fun τ hτ => by
    rw [hw, show (n₀ * w043592) • u = w043592 • n₀ • u by rw [smul_smul, Nat.mul_comm w043592 n₀], map_nsmul, map_nsmul,
      ← nsmul_sub, ← nsmul_sub]
    exact S₀.nsmul_mem (w898539 _ (w210116 τ hτ)) _
  have h := hK w a hwG hws hpa w635425
  rw [show n * p ^ w702044 * (n₀ * w043592) = (n * p ^ w702044) * (n₀ * w043592) from rfl, ← smul_smul]
  exact w209012.1 h

end w387988.w430892
