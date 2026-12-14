import P.M54078
import P.M41711
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w231710
open Matrix Complex w810138 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)

def w500984 {C A : Type} [Inv A] (ζ : A) (u p q : C → A) : Option (Fin 4 × C) → A :=
  fun o => o.elim ζ fun i => ![u, fun c => (u c)⁻¹, p, q] i.1 i.2
theorem w673593 {C A : Type} [Inv A] {ζ : A} {u p q : C → A} (P : A → Prop) (a : P ζ) (b : ∀ c, P (u c) ∧ P (u c)⁻¹)
    (c : ∀ c, P (p c)) (d : ∀ c, P (q c)) (i) : P (w500984 ζ u p q i) := by
  rcases i with _ | ⟨i, e⟩
  · exact a
  · fin_cases i
    exacts [(b e).1, (b e).2, c e, d e]
theorem w721746 {C A B : Type} [Inv A] [Inv B] (f : A → B) (h : ∀ x, f x⁻¹ = (f x)⁻¹) (ζ : A) (u p q : C → A) :
    (fun i => f (w500984 ζ u p q i)) = w500984 (f ζ) (fun c => f (u c)) (fun c => f (p c)) fun c => f (q c) := by
  funext i
  rcases i with _ | ⟨i, e⟩
  · rfl
  · fin_cases i
    exacts [rfl, h _, rfl, rfl]

theorem w467740.one' {k ν C : Type} [Field k] [Fintype C] [Nonempty C] {v : AbsoluteValue k ℝ} {ρ : ℕ} {row : ν → Fin ρ → k}
    {wt : ν → ℝ} {Q : Set ν} {b : ℝ} {r : Fin ρ → k} (h0 : 0 ≤ b) (h : ∃ j, j ∈ Q ∧ r = row j ∧ wt j ≤ b) :
    w467740 v row wt Q C b r := by
  obtain ⟨j, a, rfl, c⟩ := h
  exact w467740.v122109 (Classical.arbitrary C) a c h0

structure w704127 (S : w334845) (O C X : Type) where
  k₀ : Subfield S.G
  x : O → C → w492462 S
  l : X → w492462 S
  e : X → O → ℤ
  c₀ : O → C
  ζ : w492462 S
  u : C → w492462 S
  A : O → C → C → w492462 S
  W : C → MvPolynomial (Option (Fin 4 × C)) ℚ
  w757149 : ℕ → ValuationSubring ℂ → Prop
  w : ℕ → ℝ
  Rel : ∀ m, O → (C → S.k m) → (C → C → S.k m) → Prop
namespace w704127
variable {S : w334845} {O C X : Type} [Fintype O] [Fintype C] [Fintype X] (D : w704127 S O C X)
abbrev w132905 := Derivation D.k₀ S.G S.G
def gen : (O × C) ⊕ X → S.G := Sum.elim (fun p => w721260 S (D.x p.1 p.2)) fun χ => w721260 S (D.l χ)
def K : IntermediateField D.k₀ S.G := IntermediateField.adjoin D.k₀ (Set.range D.gen)
def v714144 (χ : X) (c : O → C) : w492462 S := D.l χ * ∏ o, D.x o (c o) ^ D.e χ o
def w131897 (δ : D.w132905) (o : O) (b : C) : S.G := ∑ c, w721260 S (D.A o b c) * δ (w721260 S (D.x o c))
def w043171 (δ : D.w132905) (o : O) (c : C) : S.G :=
  aeval (w500984 (w721260 S D.ζ) (fun e => w721260 S (D.u e)) (D.w131897 δ o) fun c' => w721260 S (D.x o c' / D.x o c)) (D.W c)
def v231836 (δ : D.w132905) (a : w492462 S) : S.G := (w721260 S a)⁻¹ * δ (w721260 S a)
def v413562 (δ : D.w132905) (χ : X) : S.G := δ (D.v231836 δ (D.l χ)) - ∑ o, D.e χ o * D.w043171 δ o (D.c₀ o)
structure v364617 : Prop where
  o : ↑D.k₀ = S.o
  alg : ∀ x, IsAlgebraic D.k₀ (w721260 S x) → w721260 S x ∈ D.k₀
  w641148 : ∀ a ∈ D.K, a ∈ S.v129527
  pos : ∃ j, D.gen j ∉ D.k₀
  one : ∀ o, D.x o (D.c₀ o) = 1
  nz : ∀ o c m m', D.x o c m ≠ 0 → D.x o c m' ≠ 0
  w730204 : ∀ χ m, D.l χ m ≠ 0
  w220534 : w721260 S D.ζ ∈ D.k₀ ∧ ∀ c, w721260 S (D.u c) ∈ D.k₀
  wt : (∀ m, @w654877 (S.k m) (S.w086941 m) (D.w757149 m) (D.w m)) ∧ Tendsto (fun m => D.w m / S.h m) S.𝒰 (𝓝 0)
  w630743 : ∃ 𝒟 : O → C → C → S.G, (∀ o c b, 𝒟 o c b ∈ D.K) ∧ ∀ (δ : D.w132905) o c, δ (w721260 S (D.x o c)) = ∑ b, 𝒟 o c b * D.w131897 δ o b
  w367541 : ∀ δ : D.w132905, (∀ o b, δ (D.w131897 δ o b) = 0) → ∀ o c, D.x o c 0 ≠ 0 →
    δ (D.v231836 δ (D.x o c)) = D.w043171 δ o c - D.w043171 δ o (D.c₀ o)
  w484229 : ∀ (δ : D.w132905) o (ω : C → w492462 S) (d : C → C → w492462 S), (∀ b, w721260 S (ω b) = D.w131897 δ o b) →
    (∀ c c', w721260 S (d c c') = δ (w721260 S (D.x o c' / D.x o c))) → ∀ᶠ m in (S.𝒰 : Filter ℕ), D.Rel m o (ω · m) fun c c' => d c c' m
  w587713 : ∃ n : ℕ, ∀ m (v : AbsoluteValue (S.k m) ℝ) E o c, w650785 v E → v 2⁻¹ ≤ E → (∀ e, v (D.u e m) ≤ E ∧ v (D.u e m)⁻¹ ≤ E) →
    D.x o c m ≠ 0 → (∀ c', v (D.x o c' m / D.x o c m) ≤ 1) → ∃ A : C → C → S.k m, (∀ b c', v (A b c') ≤ E ^ n) ∧
      ∀ ω d, D.Rel m o ω d → ∀ b, ω b = ∑ c', A b c' * d c c'
  tor : ∀ m (v : AbsoluteValue (S.k m) ℝ) (c : O → C) χ (V : ValuationSubring ℂ),
    (∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1) → (∀ p : S.k m, (p : ℂ) ∈ V ↔ v p ≤ 1) →
      ¬ D.w757149 m V → v (D.v714144 χ c m) = 1
abbrev w373012 (O C X Φ : Type) := (O × C × C) ⊕ (X × (O → C)) ⊕ Φ
def w002935 {Φ : Type} (φ : Φ → w492462 S) : w373012 O C X Φ → w492462 S :=
  Sum.elim (fun p => D.x p.1 p.2.2 / D.x p.1 p.2.1) (Sum.elim (fun p => D.v714144 p.1 p.2) φ)
def w691908 {Φ k : Type} [Field k] {ρ : ℕ} (v : AbsoluteValue k ℝ) (ω : Fin ρ → O → C → k) (ξ : w373012 O C X Φ → k)
    (d : Fin ρ → w373012 O C X Φ → k) (c : O → C) (r : Fin ρ → k) (b : ℝ) : Prop := 1 ≤ b ∧
  ((∃ o e, r = fun i => ω i o e) ∨ (∃ χ, r = fun i => (ξ (.inr (.inl (χ, c))))⁻¹ * d i (.inr (.inl (χ, c)))) ∨
    ∃ f, r = (fun i => d i (.inr (.inr f))) ∧ max 1 (v (ξ (.inr (.inr f)))) ^ 2 ≤ b)
variable {D}
omit [Fintype O] [Fintype C] [Fintype X] in
theorem w484959 (δ : D.w132905) {a : S.G} (h : a ∈ D.k₀) : δ a = 0 := δ.map_algebraMap ⟨a, h⟩
omit [Fintype O] [Fintype C] [Fintype X] in
theorem w793675 (δ : D.w132905) (e : ℤ) (a : S.G) : δ (e * a) = e * δ a := by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
omit [Fintype O] [Fintype C] [Fintype X] in
theorem w589352 (q : ℚ) : algebraMap ℚ S.G q ∈ D.k₀ := by
  rw [eq_ratCast]
  exact SubfieldClass.ratCast_mem _ q

theorem w469536 (χ : X) (c : O → C) : w721260 S (D.v714144 χ c) = w721260 S (D.l χ) * ∏ o, w721260 S (D.x o (c o)) ^ D.e χ o := by
  simp only [v714144, map_mul, map_prod, w917298]
theorem w809505 (j) : D.gen j ∈ D.K := IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
theorem w985314 {Φ : Type} {φ : Φ → w492462 S} (h : ∀ f, w721260 S (φ f) ∈ D.K) (j) : w721260 S (D.w002935 φ j) ∈ D.K := by
  rcases j with ⟨o, c, c'⟩ | ⟨χ, c⟩ | f
  · exact (w971875 _ _).symm ▸ div_mem (w809505 (.inl (o, c'))) (w809505 (.inl (o, c)))
  · exact (w469536 χ c).symm ▸ mul_mem (w809505 (.inr χ)) (prod_mem fun o _ => zpow_mem (w809505 (.inl (o, c o))) _)
  · exact h f
theorem v364617.w885525 (hD : D.v364617) (χ : X) : D.v714144 χ D.c₀ = D.l χ := by simp [v714144, hD.one]
theorem v364617.rep (hD : D.v364617) {a : S.G} (h : a ∈ D.K) : ∃ z, w721260 S z = a :=
  let ⟨z, _, e, _⟩ := hD.w641148 a h
  ⟨z, e.symm⟩
theorem v364617.w331337 (hD : D.v364617) (δ : D.w132905) (χ : X) {c : O → C} (hc : ∀ o, D.x o (c o) 0 ≠ 0) :
    D.v231836 δ (D.v714144 χ c) = D.v231836 δ (D.l χ) + ∑ o, D.e χ o * D.v231836 δ (D.x o (c o)) := by
  simp only [v231836, w469536]
  exact w628129 δ _ _ _ (fun o => w895977.2 (.of_forall fun m => hD.nz _ _ _ _ (hc o))) (w895977.2 (.of_forall (hD.w730204 χ)))
theorem v364617.v302180 (hD : D.v364617) {ρ : ℕ} (δ : Fin ρ → D.w132905) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) {Φ : Type} {φ : Φ → w492462 S}
    (h : ∀ f, w721260 S (φ f) ∈ D.K) : ∃ (d : Fin ρ → w373012 O C X Φ → w492462 S) (ω : Fin ρ → O → C → w492462 S),
      (∀ i j, w721260 S (d i j) = δ i (w721260 S (D.w002935 φ j))) ∧ ∀ i o b, w721260 S (ω i o b) = D.w131897 (δ i) o b := by
  choose d hd using fun i j => hD.rep (hK i _ (w985314 h j))
  choose z hz using fun i (p : O × C) => hD.rep (hK i _ (w809505 (.inl p)))
  exact ⟨d, fun i o b => ∑ c, D.A o b c * z i (o, c), hd, fun i o b => by
    simp only [map_sum, map_mul, hz]; rfl⟩

theorem v364617.use (hD : D.v364617) [Nonempty C] (h0 : v019152) (w730566 : w661951) {ρ : ℕ} (w592256 : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.w132905) {Φ τ : Type} [Fintype Φ] [Fintype τ] {φ : Φ → w492462 S} (hφ : ∀ f, w721260 S (φ f) ∈ D.K)
    {d : Fin ρ → w373012 O C X Φ → w492462 S} {ω : Fin ρ → O → C → w492462 S} (hd : ∀ i j, w721260 S (d i j) = δ i (w721260 S (D.w002935 φ j)))
    (hω : ∀ i o b, w721260 S (ω i o b) = D.w131897 (δ i) o b) (t : τ → w492462 S) (ht : ∀ x, w721260 S (t x) ∈ D.k₀) (a n : ℕ) (ha : 0 < a)
    (y y' : w492462 S) (h : ∀ᶠ m in (S.𝒰 : Filter ℕ), y' m ≠ 0 ∧ ∀ (v : AbsoluteValue (S.k m) ℝ) (c : O → C) (E P : ℝ),
      (∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1) → w650785 v E → (∀ x, v (t x m) ≤ E) →
      (∀ (r : Fin ρ → Fin ρ → S.k m) (b : Fin ρ → ℝ), (∀ j, w691908 v (fun i o e => ω i o e m) (D.w002935 φ · m) (fun i j => d i j m) c (r j) (b j)) →
        v (Matrix.of r).det ≤ P * ∏ j, b j) → v (y m) ≤ E ^ n * P ^ a ∧ v (y' m) ≤ E ^ n * P ^ a) :
    w721260 S y / w721260 S y' ∈ D.k₀ := by
  classical
  obtain ⟨n₀, h2⟩ := hD.w587713
  have eK : IntermediateField.adjoin D.k₀ (Set.range fun j => w721260 S (D.w002935 φ j)) = D.K :=
    le_antisymm (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact w985314 hφ j))
      (IntermediateField.adjoin.mono _ _ _ (by
        rintro _ ⟨⟨o, c⟩ | χ, rfl⟩
        · exact ⟨.inl (o, D.c₀ o, c), congrArg (w721260 S) ((congrArg (D.x o c / ·) (hD.one o)).trans (div_one _))⟩
        · exact ⟨.inr (.inl (χ, D.c₀)), congrArg (w721260 S) (hD.w885525 χ)⟩))
  refine w549742 h0 w730566 D.k₀ hD.o a (n + (Fintype.card (Fin ρ → C) + n₀ * ρ) * a) ha (D.w002935 φ) δ d
    (Sum.elim (fun _ => false) (Sum.elim (fun _ => true) fun _ => false)) D.w757149 D.w (fun j => hD.w641148 _ (w985314 hφ j))
    (by rw [eK, w592256]) (fun i j => (hd i j).symm) hD.wt.1 hD.wt.2 (Sum.elim t (w500984 2⁻¹ D.u D.u D.u)) (by
      rintro (x | x)
      · exact ht x
      · exact w673593 (fun z => w721260 S z ∈ D.k₀) (by rw [w922077, map_ofNat]; exact inv_mem (ofNat_mem _ 2))
          (fun c => ⟨hD.w220534.2 c, inv_mem (hD.w220534.2 c)⟩) hD.w220534.2 hD.w220534.2 x) y y' ?_
  have h1 := eventually_all.2 fun i => eventually_all.2 fun o =>
    hD.w484229 (δ i) o (ω i o) (fun c c' => d i (.inl (o, c, c'))) (hω i o) fun c c' => hd i _
  filter_upwards [h, h1] with m h h1
  clear eK hd hω ht w592256
  refine ⟨h.1, fun v => ?_⟩
  choose c hc using fun o => Finite.exists_max fun c => v (D.x o c m)
  have hb : ∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1 := fun o => by
    have a1 : v 1 ≤ v (D.x o (c o) m) := (congrArg v (congrFun (hD.one o) m)).ge.trans (hc o _)
    rw [map_one] at a1
    exact ⟨v.pos_iff.1 (by linarith), fun c' => by rw [map_div₀]; exact div_le_one_of_le₀ (hc o c') (v.nonneg _)⟩
  refine ⟨{j | Sum.elim (fun p => p.2.1 = c p.1) (Sum.elim (fun p => p.2 = c) fun _ => True) j}, ?_,
    fun E R hE ht hR hM => ?_⟩
  · rintro (p | ⟨χ, c'⟩ | f) hj e
    · exact absurd e Bool.false_ne_true
    · obtain rfl : c' = c := hj
      refine ⟨?_, fun V => hD.tor m v _ χ V hb⟩
      change D.l χ m * (∏ o, D.x o (c' o) ^ D.e χ o) m ≠ 0
      rw [Finset.prod_apply]
      exact mul_ne_zero (hD.w730204 χ m) (Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (hb o).1)
    · exact absurd e Bool.false_ne_true
  have w465394 : 1 ≤ E ^ n₀ := one_le_pow₀ hE.1
  have := h.2 v c E (E ^ (Fintype.card (Fin ρ → C) + n₀ * ρ) * R) hb hE (fun x => ht (.inl x)) fun r b hr => by
    have w747348 : ∀ j, b j ≤ E ^ n₀ * b j := fun j => le_mul_of_one_le_left (zero_le_one.trans (hr j).1) w465394
    have w277002 : ∀ j, 0 ≤ E ^ n₀ * b j := fun j => (zero_le_one.trans (hr j).1).trans (w747348 j)
    refine (w061499 (C := C) hE hR (fun j => (w123263 _ _ _ _).le) hM w277002 fun j => ?_).trans (le_of_eq ?_)
    · obtain ⟨a1, ⟨o, e, a2⟩ | ⟨χ, a2⟩ | ⟨f, a2, a3⟩⟩ := hr j
      · obtain ⟨A, a3, w560602⟩ := h2 m v E o (c o) hE (ht (.inr none))
          (fun e => ⟨ht (.inr (some (0, e))), ht (.inr (some (1, e)))⟩) (hb o).1 (hb o).2
        refine ⟨A e, fun c' => .inl (o, c o, c'), a2.trans (funext fun i => (w560602 _ _ (h1 i o) e).trans ?_),
          fun c' => ⟨rfl, mul_le_mul (a3 e c') (le_trans ?_ a1) (w123263 _ _ _ _).le (zero_le_one.trans w465394)⟩⟩
        · rw [Finset.sum_apply]
          exact Finset.sum_congr rfl fun c' _ => congrArg (A e c' * ·) ((congrArg (· * _) inv_one).trans (one_mul _)).symm
        · exact le_of_eq ((congrArg (· ^ 2) (max_eq_left ((hb o).2 c'))).trans (one_pow 2))
      · exact w467740.one' (w277002 j) ⟨Sum.inr (Sum.inl (χ, c)), rfl, a2, a1.trans (w747348 j)⟩
      · exact w467740.one' (w277002 j) ⟨Sum.inr (Sum.inr f), trivial,
          a2.trans (funext fun i => ((congrArg (· * _) inv_one).trans (one_mul _)).symm), a3.trans (w747348 j)⟩
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      ring
  rwa [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add] at this
end w704127

end w228282.w642562.w231710
