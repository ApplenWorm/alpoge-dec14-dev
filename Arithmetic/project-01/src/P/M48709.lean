import P.M73263
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w546555.w384949
open MvPolynomial Filter E291425
noncomputable section
variable {L τ τ' : Type} [Field L]

abbrev v691239 : Filter ℕ := hyperfilter ℕ
abbrev w650785 (L : Type) : Type := Germ v691239 L
def π : (ℕ → L) →+* w650785 L := Germ.coeRingHom v691239
abbrev ev (L : Type) [Field L] (n : ℕ) : (ℕ → L) →+* L := Pi.evalRingHom (fun _ => L) n
theorem w970327 {a b : ℕ → L} : π a = π b ↔ ∀ᶠ n in v691239, a n = b n := Germ.coe_eq
theorem w153485 {a : ℕ → L} : π a = 0 ↔ ∀ᶠ n in v691239, a n = 0 := by rw [← map_zero π, w970327]; rfl
theorem w200714 {a : ℕ → L} : π a ≠ 0 ↔ ∀ᶠ n in v691239, a n ≠ 0 := w153485.not.trans Ultrafilter.eventually_not.symm
theorem w444535 (a : ℕ → L) : ∀ᶠ n in v691239, a n = 0 ↔ π a = 0 := by
  by_cases h : π a = 0
  · exact (w153485.1 h).mono fun _ e => iff_of_true e h
  · exact (w200714.1 h).mono fun _ e => iff_of_false e h
theorem w036962 : Function.Surjective (π (L := L)) := Quot.mk_surjective
theorem w530065 (z : τ → w650785 L) : ∃ y : ℕ → τ → L, z = fun i => π fun n => y n i := by
  choose y hy using fun i => w036962 (z i)
  exact ⟨fun n i => y i n, funext fun i => (hy i).symm⟩
theorem v343910 [Finite τ] {y : ℕ → τ → L} : (fun i => π fun n => y n i) = 0 ↔ ∀ᶠ n in v691239, y n = 0 := by
  simp only [funext_iff, Pi.zero_apply, w153485, eventually_all]
theorem w931821 {X : Type} {Φ : ℕ → X → Prop} (h : ∀ x : ℕ → X, ∀ᶠ n in v691239, Φ n (x n)) : ∀ᶠ n in v691239, ∀ x, Φ n x := by
  by_contra c
  replace c := (Ultrafilter.eventually_not.2 c).mono fun _ => not_forall.1
  obtain ⟨_, x₀, -⟩ := c.exists
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨x, hx⟩ := c.choice
  obtain ⟨_, a, b⟩ := (hx.and (h x)).exists
  exact a b
theorem w046667 {m : ℕ → ℕ} {b : ℕ} (h : ∀ᶠ n in v691239, m n ≤ b) : ∃ k ≤ b, ∀ᶠ n in v691239, m n = k :=
  (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic b)).1 (h.mono fun n e => ⟨m n, e, rfl⟩)
theorem v417229 [IsAlgClosed L] : IsAlgClosed (w650785 L) := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (Polynomial.mem_lifts_of_surjective w036962 p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (ev L i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨π x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from funext fun i =>
    (Polynomial.eval₂_at_apply (ev L i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)), map_zero]

def w977758 (A : ℕ → MvPolynomial τ L) (B : MvPolynomial τ (w650785 L)) : Prop :=
  ∃ P : MvPolynomial τ (ℕ → L), map π P = B ∧ ∀ᶠ n in v691239, map (ev L n) P = A n
theorem w645728 [Finite τ] {A : ℕ → MvPolynomial τ L} {b : ℕ} (h : ∀ᶠ n in v691239, (A n).totalDegree ≤ b) : ∃ B, w977758 A B := by
  classical
  refine ⟨_, ∑ α ∈ (Finsupp.finite_of_degree_le (σ := τ) b).toFinset, monomial α fun n => (A n).coeff α, rfl,
    h.mono fun n e => MvPolynomial.ext _ _ fun α => ?_⟩
  simp only [coeff_map, coeff_sum, coeff_monomial, Finset.sum_ite_eq', Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  split_ifs with c
  · rfl
  · exact (coeff_eq_zero_of_totalDegree_lt (e.trans_lt (not_le.1 c))).symm
theorem w462592 (B : MvPolynomial τ (w650785 L)) : ∃ A, w977758 A B := by
  obtain ⟨P, rfl⟩ := map_surjective π w036962 B
  exact ⟨_, P, rfl, .of_forall fun _ => rfl⟩
theorem w626910 {K : Type} [Field K] {P : MvPolynomial τ K} : IsUnit P ↔ P ≠ 0 ∧ P.totalDegree = 0 :=
  ⟨fun h => ⟨h.ne_zero, (isUnit_iff_totalDegree_of_isReduced.1 h).2⟩, fun h => isUnit_iff_totalDegree_of_isReduced.2
    ⟨Ne.isUnit fun e => h.1 (by rw [totalDegree_eq_zero_iff_eq_C.1 h.2, e, map_zero]), h.2⟩⟩
namespace w977758
variable {A A' : ℕ → MvPolynomial τ L} {B B' : MvPolynomial τ (w650785 L)}
theorem congr (h : w977758 A B) (e : ∀ᶠ n in v691239, A n = A' n) : w977758 A' B :=
  h.imp fun _ p => ⟨p.1, (p.2.and e).mono fun _ a => a.1.trans a.2⟩
theorem coeff (h : w977758 A B) (α) : B.coeff α = π fun n => (A n).coeff α := by
  obtain ⟨P, rfl, e⟩ := h
  rw [coeff_map, w970327]
  exact e.mono fun n e => by rw [← e, coeff_map]; rfl
theorem v843634 (h : w977758 A B) : ∀ᶠ n in v691239, (A n).support = B.support := by
  obtain ⟨P, rfl, e⟩ := h
  filter_upwards [e, (eventually_all_finset P.support).2 fun α _ => w444535 (P.coeff α)] with n e u
  ext α
  rw [← e, mem_support_iff, mem_support_iff, coeff_map, coeff_map]
  by_cases c : P.coeff α = 0
  · rw [c, map_zero, map_zero]; exact iff_of_false (fun e => e rfl) fun e => e rfl
  · exact (u α (mem_support_iff.2 c)).not
theorem iff (h : w977758 A B) (p : Finset (τ →₀ ℕ) → Prop) : p B.support ↔ ∀ᶠ n in v691239, p (A n).support :=
  ⟨fun a => h.v843634.mono fun _ e => e ▸ a, fun a => let ⟨_, u, v⟩ := (a.and h.v843634).exists; v ▸ u⟩
theorem v665726 (h : w977758 A B) : B = 0 ↔ ∀ᶠ n in v691239, A n = 0 := by simpa only [support_eq_empty] using h.iff (· = ∅)
theorem w132972 (h : w977758 A B) {M : Type} [AddCommMonoid M] (w : τ → M) (e : M) :
    B.IsWeightedHomogeneous w e ↔ ∀ᶠ n in v691239, (A n).IsWeightedHomogeneous w e := by
  simpa only [mem_support_iff, IsWeightedHomogeneous] using h.iff fun s => ∀ ⦃d⦄, d ∈ s → Finsupp.weight w d = e
theorem hom (h : w977758 A B) (e : ℕ) : B.IsHomogeneous e ↔ ∀ᶠ n in v691239, (A n).IsHomogeneous e := h.w132972 1 e
theorem v957260 (h : w977758 A B) : ∀ᶠ n in v691239, (A n).totalDegree = B.totalDegree :=
  h.v843634.mono fun _ e => by rw [totalDegree, totalDegree, e]
theorem v791575 (h : w977758 A B) : IsUnit B ↔ ∀ᶠ n in v691239, IsUnit (A n) := by
  simpa only [w626910, totalDegree, ne_eq, support_eq_empty] using
    h.iff fun s => s ≠ ∅ ∧ (s.sup fun d => d.sum fun _ e => e) = 0
theorem mul (h : w977758 A B) (h' : w977758 A' B') : w977758 (fun n => A n * A' n) (B * B') := by
  obtain ⟨P, rfl, e⟩ := h
  obtain ⟨P', rfl, e'⟩ := h'
  exact ⟨P * P', map_mul _ _ _, (e.and e').mono fun n a => by rw [map_mul, a.1, a.2]⟩
theorem v121055 (h : w977758 A B) (h' : w977758 A' B') : w977758 (fun n => A n - A' n) (B - B') := by
  obtain ⟨P, rfl, e⟩ := h
  obtain ⟨P', rfl, e'⟩ := h'
  exact ⟨P - P', map_sub _ _ _, (e.and e').mono fun n a => by rw [map_sub, a.1, a.2]⟩
theorem eq (h : w977758 A B) (h' : w977758 A' B') : B = B' ↔ ∀ᶠ n in v691239, A n = A' n := by
  simpa only [sub_eq_zero] using (h.v121055 h').v665726
theorem C (c : ℕ → L) : w977758 (fun n => (C (c n) : MvPolynomial τ L)) (C (π c)) :=
  ⟨MvPolynomial.C c, map_C _ _, .of_forall fun _ => map_C _ _⟩
theorem const (G : MvPolynomial τ L) : w977758 (fun _ => G) (map (π.comp (Pi.constRingHom ℕ L)) G) :=
  ⟨map (Pi.constRingHom ℕ L) G, map_map _ _ _, .of_forall fun _ => (map_map _ _ _).trans (map_id G)⟩
theorem v011456 [Finite τ] {g : ℕ → τ → MvPolynomial τ' L} {g' : τ → MvPolynomial τ' (w650785 L)} (hg : ∀ i, w977758 (fun n => g n i) (g' i))
    (h : w977758 A B) : w977758 (fun n => bind₁ (g n) (A n)) (bind₁ g' B) := by
  obtain ⟨P, rfl, e⟩ := h
  choose Q w087246 w105579 using hg
  exact ⟨bind₁ Q P, by rw [map_bind₁, funext w087246], (e.and (eventually_all.2 w105579)).mono fun n a => by
    rw [map_bind₁, funext a.2, a.1]⟩
theorem eval (h : w977758 A B) (y : ℕ → τ → L) : eval (fun i => π fun n => y n i) B = π fun n => eval (y n) (A n) := by
  obtain ⟨P, rfl, e⟩ := h
  rw [show (fun i => π fun n => y n i) = π ∘ fun i n => y n i from rfl, ← map_eval, w970327]
  refine e.mono fun n e => ?_
  rw [← e, show y n = ev L n ∘ fun i n => y n i from rfl, ← map_eval, Pi.evalRingHom_apply]
theorem v375454 (h : w977758 A B) (h' : w977758 A' B') (d : B ∣ B') : ∀ᶠ n in v691239, A n ∣ A' n := by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨c', hc⟩ := w462592 c
  exact ((h'.eq (h.mul hc)).1 rfl).mono fun n e => ⟨_, e⟩
theorem v113605 [Finite τ] (h : w977758 A B) (p : ∀ᶠ n in v691239, Prime (A n)) : Prime B := by
  refine Irreducible.prime ⟨fun u => ?_, fun a b e => ?_⟩
  · obtain ⟨_, x, y⟩ := (p.and (h.v791575.1 u)).exists
    exact x.not_unit y
  · obtain ⟨a', ha⟩ := w462592 a
    obtain ⟨b', hb⟩ := w462592 b
    rw [ha.v791575, hb.v791575, ← Ultrafilter.eventually_or]
    exact (p.and ((h.eq (ha.mul hb)).1 e)).mono fun n x => x.1.irreducible.isUnit_or_isUnit x.2
end w977758
theorem w849465 [Finite τ] [Finite τ'] {g : ℕ → τ → MvPolynomial τ' L} {g' : τ → MvPolynomial τ' (w650785 L)}
    (hg : ∀ i, w977758 (fun n => g n i) (g' i)) :
    (∀ t, (∀ i, eval t (g' i) = 0) → t = 0) ↔ ∀ᶠ n in v691239, ∀ t, (∀ i, eval t (g n i) = 0) → t = 0 := by
  have k : ∀ y : ℕ → τ' → L, (∀ i, eval (fun i => π fun n => y n i) (g' i) = 0) ↔ ∀ᶠ n in v691239, ∀ i, eval (y n) (g n i) = 0 :=
    fun y => by simp only [fun i => (hg i).eval y, w153485, eventually_all]
  refine ⟨fun h => w931821 fun y => Ultrafilter.eventually_imp.2 fun a => v343910.1 (h _ ((k y).2 a)), fun h t a => ?_⟩
  obtain ⟨y, rfl⟩ := w530065 t
  exact v343910.2 ((h.and ((k y).1 a)).mono fun n e => e.1 _ e.2)
theorem w442019 {m : ℕ} {ι : ℕ → Fin 3 → w704041 L 1} {q : ℕ → w704041 L 2} (h : ∀ᶠ n in v691239, w682678 m (ι n) (q n)) :
    ∃ ι' q', w682678 m ι' q' ∧ (∀ i, w977758 (fun n => ι n i) (ι' i)) ∧ w977758 q q' := by
  choose ι' a using fun i => w645728 (h.mono fun n e => (e.hom.1 i).totalDegree_le)
  obtain ⟨q', b⟩ := w645728 (h.mono fun n e => e.hom.2.totalDegree_le)
  exact ⟨ι', q', ⟨⟨fun i => ((a i).hom m).2 (h.mono fun n e => e.hom.1 i), (b.hom m).2 (h.mono fun n e => e.hom.2)⟩,
    (w849465 a).2 (h.mono fun n e => e.nz), b.v113605 (h.mono fun n e => e.prime),
    (w977758.v011456 a b).v665726.2 (h.mono fun n e => e.on)⟩, a, b⟩
theorem w375778 {R I : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {q : I → R} (p : ∀ n, Prime (q n))
    (ne : ∀ i j, q i ∣ q j → i = j) {G : R} (h : G ≠ 0) : {n | q n ∣ G}.Finite := by
  classical
  refine ((UniqueFactorizationMonoid.factors G).toFinset.finite_toSet.biUnion (t := fun r => {n | Associated (q n) r})
    fun r _ => Set.Subsingleton.finite fun i a j b => ne i j (a.trans b.symm).dvd).subset fun n d => ?_
  obtain ⟨r, a, b⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h (p n).irreducible d
  exact Set.mem_biUnion (Finset.mem_coe.2 (Multiset.mem_toFinset.2 a)) b
theorem w748111 {K M : Type} [CommRing K] [AddCommMonoid M] {w : τ → M} {e : M} {R : MvPolynomial τ K}
    (h : R.IsWeightedHomogeneous w e) (l : M →+ ℕ) {g : τ → MvPolynomial τ' K} (hg : ∀ i, (g i).IsHomogeneous (l (w i))) :
    (bind₁ g R).IsHomogeneous (l e) := by
  rw [R.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [bind₁_monomial, ← h (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum, map_sum]
  refine (IsHomogeneous.prod _ _ _ fun i _ => ?_).C_mul _
  rw [map_nsmul, smul_eq_mul, mul_comm]
  exact (hg i).pow _
theorem w979088 {K : Type} [CommRing K] (y : τ' → K) (g : τ → MvPolynomial τ' K) (R : MvPolynomial τ K) :
    eval y (bind₁ g R) = eval (fun i => eval y (g i)) R := aeval_bind₁ y g R

end
end w901613.w546555.w384949
