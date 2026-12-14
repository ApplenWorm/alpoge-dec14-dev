import P.M39760
import P.M23748

set_option autoImplicit false
noncomputable section
namespace w581521.w418758.w837581
open Matrix w260135
open w810138 (v460876 w613553 w238469)
variable {g l : ℕ} [Fact l.Prime]

theorem w579591 {G : Set (v460876 g ℚ_[l])} (h : ∀ x ∈ G, v201174 x = -x) {x : v460876 g ℚ_[l]} (m : x ∈ w702044 G) : v201174 x ∈ w702044 G := by
  obtain ⟨⟨x', n⟩, s, p⟩ := m
  have a : ∀ x ∈ Algebra.adjoin ℚ_[l] G, v201174 x ∈ Algebra.adjoin ℚ_[l] G := fun x m => by
    obtain ⟨y, a, b⟩ := w671503 (Q := J (Fin g) ℚ_[l])
      (fun x m => ⟨-x, neg_mem (Algebra.subset_adjoin m), by rw [w689833, h x m]⟩) m
    rwa [w620601 b]
  have k : ∀ {a b : v460876 g ℚ_[l]}, (∀ z ∈ G, a * z * b ∈ G) → ∀ z ∈ G, v201174 b * z * v201174 a ∈ G := fun e z m => by
    have := h _ (e z m)
    rw [w288762, w288762, h z m, neg_mul, mul_neg, neg_inj, ← mul_assoc] at this
    rw [this]; exact e z m
  refine ⟨⟨v201174 x', a _ n.m, a _ n.m', by rw [← w288762, n.symm.i, w647321],
    fun z m => ⟨k (fun z m => (n.g z m).2) z m, k (fun z m => (n.g z m).1) z m⟩⟩, s, fun j => ?_⟩
  have e : ∀ j : ℕ, v201174 x ^ j = v201174 (x ^ j) := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, w647321]
    | succ j ih => rw [pow_succ, ih, pow_succ', w288762]
  rw [w846178, e, v201174, ← smul_mul_assoc, ← mul_smul_comm]
  exact w833227 (p j)
theorem w587278 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Ψ : Matrix ι ι ℚ_[l] →ₐ[ℚ_[l]] Matrix κ κ ℚ_[l]) (i : Function.Injective Ψ) {G : Set (Matrix ι ι ℚ_[l])}
    {x : Matrix κ κ ℚ_[l]} (m : x ∈ w702044 (Ψ '' G)) : ∃ a ∈ w702044 G, Ψ a = x := by
  obtain ⟨⟨x', m, m', e, n⟩, p⟩ := m
  rw [← AlgHom.map_adjoin, Subalgebra.mem_map] at m m'
  obtain ⟨a, m, rfl⟩ := m
  obtain ⟨a', m', rfl⟩ := m'
  refine ⟨a, ⟨⟨a', m, m', i (by rw [map_mul, map_one, e]), fun z c => ?_⟩, w540010 Ψ i p⟩, rfl⟩
  simpa only [← map_mul, i.mem_set_image] using n _ ⟨z, c, rfl⟩

theorem w409215 (l1 : w810138.v804937) (w485162 : F.w814132) (w575353 : w443054) (r1 : w590087) : w983492 := fun D g =>
  ⟨(Fintype.card (w613553 g)).factorial, fun y U ρ τ i u M M0 => by
  obtain ⟨_, z⟩ := r1 D g
  replace z := z y U ρ τ i u
  have b := u.re.2.2.2.1
  obtain ⟨N, w314287, o⟩ := w375114 u.re.1.1.2.1 ((w485162 D U y).2 u.re.1).2.1 (fun x h => (b x h).2) u.im.1 u.im.2.2
  have m0 := (Fintype.card (w613553 g)).factorial_pos
  generalize (Fintype.card (w613553 g)).factorial = m at m0 o
  replace o : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ Submonoid.closure (w413139 U ρ i m l), (N : ℚ_[l]) • x ∈ w635444 l :=
    fun l _ => o _ (PadicInt.subring l)
  have L : ∀ l : ℕ, ∃ s : ℕ, ∀ [Fact l.Prime], ∀ x ∈ Submonoid.closure (w413139 U ρ i m l ∪ w702044 (w413139 U ρ i m l)), w846178 s x := fun l => by
    by_cases p : l.Prime
    swap
    · exact ⟨0, @fun h => (p h.1).elim⟩
    haveI := Fact.mk p
    obtain ⟨Λ, _, ε, e⟩ := w130032 (Algebra.adjoin ℚ_[l] (w413139 U ρ i m l))
    obtain ⟨_, _, d⟩ := z.dA
    obtain ⟨s, c, c1, c2⟩ := Nat.exists_eq_pow_mul_and_not_dvd w314287.ne' l p.ne_one
    have c0 : c ≠ 0 := fun e => c1 (e ▸ dvd_zero l)
    obtain ⟨s, h⟩ := w449706.v454453 ⟨e, by rw [z.w648733 m l m0]; exact ⟨_, _, d.w910061⟩, s, fun x h => by
      have := w451333 (w700698 c1) (o l x h)
      rwa [c2, mul_comm, Nat.cast_mul, mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 c0), Nat.cast_pow,
        ← _root_.zpow_natCast] at this⟩
    exact ⟨s, @fun _ => h⟩
  choose s hs using L
  obtain ⟨B, B', w617143, w020316, w209388⟩ := w022620 (fun l _ => Submonoid.closure (w413139 U ρ i m l ∪ {x ∈ w702044 (w413139 U ρ i m l) | l ∣ M}))
    (N := (∏ l ∈ M.divisors, l ^ s l) * N)
    (Nat.mul_pos (Finset.prod_pos fun l h => pow_pos (Nat.pos_of_mem_divisors h) _) w314287) fun l _ x h => by
      by_cases d : l ∣ M
      · obtain ⟨c, e⟩ := (Finset.dvd_prod_of_mem (fun l => l ^ s l) (Nat.mem_divisors.2 ⟨d, M0.ne'⟩)).mul_right N
        rw [e, mul_comm, Nat.cast_mul, mul_smul, Nat.cast_pow, ← _root_.zpow_natCast]
        exact w451333 (natCast_mem _ c) (hs l x (Submonoid.closure_mono (Set.union_subset_union_right _ fun _ => And.left) h))
      rw [Nat.cast_mul, mul_smul]
      exact w451333 (natCast_mem _ _) (o l x (Submonoid.closure_mono (Set.union_subset subset_rfl fun _ a => (d a.2).elim) h))
  obtain ⟨E, e⟩ := w576080 w617143 w020316
  have c := (l1 g).1 τ u.re.2.1
  have p : w682678 y U ρ i (J (Fin g) ℚ) (w810138.w040329 τ) := ⟨u.re.1, u.re.2.2.1, fun x h => ⟨(b x h).1, u.im.2.2 x h, (b x h).2⟩,
    ⟨u.im.1, u.im.2.1⟩, ⟨c.1, by rw [w629516]; exact c.2.2.1, fun x h => (w575353 D g U ρ y τ u.re x h).2⟩, u.un, u.w040329⟩
  obtain ⟨τ', -, u'⟩ := p.w316179 E
  have q : ∀ (l : ℕ) [Fact l.Prime], w413139 U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) (E.Ψ ℚ i) m l = E.Ψ ℚ_[l] '' w413139 U ρ i m l :=
    fun l _ => w043516 (E.Ψ ℚ) (E.Ψ ℚ_[l]) (E.map _) m (PadicInt.subring l)
  have sp : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ w413139 U ρ i m l, v201174 x = -x := fun l _ x h =>
    w106288.1 (w067346 u.im.2.1 (fun x h => (b x h).1) m (PadicInt.subring l) x h)
  refine ⟨_, τ', _, ⟨u', m0, fun l _ x h => ?_, fun l _ d x h => ?_⟩, fun r c => ⟨c.1, fun A h k t n => ?_⟩⟩
  · rw [q] at h
    obtain ⟨x, h, rfl⟩ := h
    have := w209388 l x (Submonoid.subset_closure (.inl h))
    exact e _ _ x this (by rw [← v201174, sp l x h, mul_neg, neg_mul]; exact neg_mem this)
  · rw [q] at h
    obtain ⟨x, a, rfl⟩ := w587278 _ (E.inj _) h
    exact e _ _ x (w209388 l x (Submonoid.subset_closure (.inr ⟨a, d⟩)))
      (w209388 l _ (Submonoid.subset_closure (.inr ⟨w579591 (sp l) a, d⟩)))
  obtain ⟨A, a, rfl⟩ : ∃ a ∈ Algebra.adjoin ℚ (ρ '' U), E.Ψ ℚ a = A := by
    rw [← Subalgebra.mem_map, AlgHom.map_adjoin, Set.image_image]; exact h
  exact c.2 A a (fun x a => E.inj ℚ (by rw [map_mul, map_mul]; exact k x a)) t
    (AlgHom.spectrum_apply_subset (E.Ψ ℂ) (w693447 ℂ A) (by rw [← E.map]; exact n))⟩

end w581521.w418758.w837581
