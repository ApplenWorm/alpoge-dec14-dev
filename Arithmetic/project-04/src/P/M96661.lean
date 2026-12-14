import P.M33594
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

namespace w816080
variable (σ : w816080) {ι : Type} [Fintype ι]
def w236753 : Type := {q : σ.I → v286093 // ∀ N : ℕ, 0 < N → ∀ᶠ i in σ.U, (q i).v N = 1}
def w736026 (q : σ.w236753) : ValuationSubring σ.Q := (σ.w571674 q.1).choose
theorem w827284 (q : σ.w236753) : Over w687479 (σ.w736026 q) := (σ.w571674 q.1).choose_spec.1
theorem w252497 (q : σ.w236753) (x y : σ.Q) : (σ.w736026 q).valuation x ≤ (σ.w736026 q).valuation y ↔
    ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) ≤ (q.1 i).v (σ.rep y i) := ((σ.w571674 q.1).choose_spec.2 x y).trans ⟨fun ⟨N, hN, h⟩ =>
    (h.and (q.2 N hN)).mono fun i h => by simpa [h.2] using h.1, fun h => ⟨1, one_pos, by simpa using h⟩⟩
theorem w131317 (q : σ.w236753) (x : σ.Q) : ((σ.w736026 q).valuation x = 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) = 1) ∧
    ((σ.w736026 q).valuation x < 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) < 1) ∧
    (x ∈ σ.w736026 q ↔ ∀ᶠ i in σ.U, σ.rep x i ∈ (q.1 i).1) := by
  have h1 : (σ.w736026 q).valuation x ≤ 1 ↔ ∀ᶠ i in σ.U, (q.1 i).v (σ.rep x i) ≤ 1 := by
    rw [← map_one (σ.w736026 q).valuation, w252497]
    exact eventually_congr (σ.w628979.mono fun i h => by rw [h, map_one])
  have h2 : 1 ≤ (σ.w736026 q).valuation x ↔ ∀ᶠ i in σ.U, 1 ≤ (q.1 i).v (σ.rep x i) := by
    rw [← map_one (σ.w736026 q).valuation, w252497]
    exact eventually_congr (σ.w628979.mono fun i h => by rw [h, map_one])
  refine ⟨by simp only [le_antisymm_iff, eventually_and, h1, h2], by simp only [← not_le, h2, Ultrafilter.eventually_not], ?_⟩
  simpa only [ValuationSubring.valuation_le_one_iff] using h1
theorem w615165 (q : σ.w236753) (a : ι → σ.Q) : ∃ x, w874281 (σ.w736026 q) a = (σ.w736026 q).valuation x ∧
    ∀ᶠ i in σ.U, w874281 (q.1 i).1 (fun j => σ.rep (a j) i) = (q.1 i).v (σ.rep x i) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, by simp [w874281]; rfl, σ.w647756.mono fun i h => by simp [w874281, h]; rfl⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => (σ.w736026 q).valuation (a j)
  exact ⟨a j, le_antisymm (Finset.sup_le fun j _ => hj j)
    (Finset.le_sup (f := fun j => (σ.w736026 q).valuation (a j)) (Finset.mem_univ j)),
    (eventually_all.2 fun j' => (σ.w252497 q _ _).1 (hj j')).mono fun i h => le_antisymm (Finset.sup_le fun j _ => h j)
      (Finset.le_sup (f := fun j => (q.1 i).v (σ.rep (a j) i)) (Finset.mem_univ j))⟩
theorem w032694 {ι' : Type} [Fintype ι'] (q : σ.w236753) (a : ι → σ.Q) (b : ι' → σ.Q) (x : σ.Q) :
    w874281 (σ.w736026 q) a ≤ (σ.w736026 q).valuation x * w874281 (σ.w736026 q) b ↔ ∀ᶠ i in σ.U,
      w874281 (q.1 i).1 (fun j => σ.rep (a j) i) ≤ (q.1 i).v (σ.rep x i) * w874281 (q.1 i).1 fun j => σ.rep (b j) i := by
  obtain ⟨a', h1, h2⟩ := σ.w615165 q a
  obtain ⟨b', h3, h4⟩ := σ.w615165 q b
  rw [h1, h3, ← map_mul, w252497]
  exact eventually_congr ((h2.and (h4.and (σ.w554532 x b'))).mono fun i h => by rw [h.1, h.2.1, h.2.2, map_mul])
def w041711 (q : σ.w236753) : σ.Q := ((fun i => ((q.1 i).v157470 : w687479) : σ.I → w687479) : σ.Q)
theorem w635279 (q : σ.w236753) : ∃ E : IntermediateField w687479 σ.Q, ∀ a, a ∈ E ↔ ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).w265173 := ⟨{
    carrier := {a | ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).w265173}
    mul_mem' := fun {a b} ha hb => ((σ.w554532 a b).and (Eventually.and ha hb)).mono fun i h => h.1 ▸ mul_mem h.2.1 h.2.2
    add_mem' := fun {a b} ha hb => ((σ.w081756 a b 0 0).and (Eventually.and ha hb)).mono fun i h =>
      h.1.1 ▸ add_mem h.2.1 h.2.2
    algebraMap_mem' := fun c => (w527572 c).elim fun N hN => ((σ.w081756 0 0 c 0).and (q.2 N hN.1)).mono fun i h =>
      h.1.2.2.2.2.1.symm ▸ hN.2 _ h.2
    inv_mem' := fun a ha => ((σ.w081756 a a 0 0).and ha).mono fun i h => h.1.2.2.1 ▸ inv_mem h.2 }, fun _ => Iff.rfl⟩
def w648184 (q : σ.w236753) : IntermediateField w687479 σ.Q := (σ.w635279 q).choose
theorem w310294 (q : σ.w236753) (a) : a ∈ σ.w648184 q ↔ ∀ᶠ i in σ.U, σ.rep a i ∈ (q.1 i).w265173 := (σ.w635279 q).choose_spec a
def w338154 (s : Set σ.w236753) : ℝ≥0∞ :=
  ⨅ (T : σ.I → Set v286093) (_ : ∀ q ∈ s, ∀ᶠ i in σ.U, q.1 i ∈ T i), σ.w573097 fun i => v046139 (T i)
theorem w465383 {s : Set σ.w236753} (T : σ.I → Set v286093) (h : ∀ q ∈ s, ∀ᶠ i in σ.U, q.1 i ∈ T i) :
    σ.w338154 s ≤ σ.w573097 fun i => v046139 (T i) := iInf₂_le T h
theorem w561823 {s : Set σ.w236753} (T : σ.I → Set v286093) (h : ∀ q : σ.w236753, (∀ᶠ i in σ.U, q.1 i ∈ T i) → q ∈ s) :
    (σ.w573097 fun i => v046139 (T i)) ≤ σ.w338154 s := by
  refine le_iInf₂ fun T' hT' => ?_
  by_cases e : ∀ n : ℕ, ∀ᶠ i in σ.U, ∃ O : v286093, O ∈ T i ∧ O ∉ T' i ∧ ∀ N : ℕ, 0 < N → N ≤ n → O.v N = 1
  · obtain ⟨q, hq⟩ := σ.v930599 _ (fun n n' i O l h => ⟨h.1, h.2.1, fun N h0 hN => h.2.2 N h0 (hN.trans l)⟩) e
    obtain ⟨i, h1, h2⟩ := ((hq 0).and (hT' _ (h ⟨q, fun N hN => (hq N).mono fun i h => h.2.2 N hN le_rfl⟩
      ((hq 0).mono fun i h => h.1)))).exists
    exact (h1.2.1 h2).elim
  obtain ⟨n, hn⟩ := not_forall.1 e
  refine (σ.w721350 (g := fun i => v046139 (T' i) + v046139 {O | O.v (n.factorial : w687479) ≠ 1})
    ((Ultrafilter.eventually_not.2 hn).mono fun i h => (w615536 fun O hO => ?_).trans (w085221 _ _))).trans_eq ?_
  · refine or_iff_not_imp_left.2 fun h' e => h ⟨O, hO, h', fun N h0 hN => ?_⟩
    exact ((O.1.valuation_le_one_iff _).2 (natCast_mem _ N)).eq_or_lt.resolve_right fun l =>
      ((O.w893713.2 _).2 (((O.w893713.2 N).1 l).trans (Nat.dvd_factorial h0 hN))).ne e
  · rw [w815948, σ.w452297 (w327596 n.factorial_pos), add_zero]
theorem w543841 : σ.w338154 ∅ = 0 := le_zero_iff.1 ((σ.w465383 (fun _ => ∅) fun _ h => h.elim).trans_eq
  (by rw [w352668]; exact σ.w452297 ENNReal.zero_ne_top))
theorem w450563 (s s' : Set σ.w236753) (h : s ⊆ s') : σ.w338154 s ≤ σ.w338154 s' := le_iInf₂ fun T hT => σ.w465383 T fun q hq => hT q (h hq)
theorem w430459 (s s' : Set σ.w236753) : σ.w338154 (s ∪ s') ≤ σ.w338154 s + σ.w338154 s' := by
  conv_rhs => simp only [w338154, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun T' h' => le_iInf₂ fun T h => (σ.w465383 (fun i => T i ∪ T' i) fun q hq => hq.elim
    (fun e => (h q e).mono fun _ => .inl) fun e => (h' q e).mono fun _ => .inr).trans ?_
  rw [← w815948]
  exact σ.w721350 (.of_forall fun i => w085221 _ _)
theorem w528120 (a : σ.Q) : σ.w338154 {q | a ∉ σ.w648184 q} = σ.w444202 a := by
  have e : ∀ q : σ.w236753, a ∉ σ.w648184 q ↔ ∀ᶠ i in σ.U, q.1 i ∈ {O : v286093 | σ.rep a i ∉ O.w265173} := fun q =>
    (not_congr (σ.w310294 q a)).trans Ultrafilter.eventually_not.symm
  rw [w444202, v999886]
  simp only [w029936]
  exact le_antisymm (σ.w465383 _ fun q => (e q).1) (σ.w561823 _ fun q => (e q).2)
theorem w584281 (q : σ.w236753) : ∀ᶠ i in σ.U, σ.rep (σ.w041711 q) i = (q.1 i).v157470 := σ.w992459 _
theorem w840212 (q : σ.w236753) : σ.w041711 q ≠ 0 ∧ (σ.w736026 q).valuation (σ.w041711 q) < 1 ∧
    ∀ a ∈ σ.w648184 q, (σ.w736026 q).valuation a < 1 → (σ.w736026 q).valuation a ≤ (σ.w736026 q).valuation (σ.w041711 q) := by
  refine ⟨fun e => ?_, (σ.w131317 q _).2.1.2 ((σ.w584281 q).mono fun i h => h ▸ ((q.1 i).w893713.2 _).2 dvd_rfl),
    fun a ha h => (σ.w252497 q _ _).2 (((σ.w584281 q).and (((σ.w310294 q a).1 ha).and ((σ.w131317 q _).2.1.1 h))).mono
      fun i h => h.1 ▸ (q.1 i).w442971.1 _ h.2.1 h.2.2)⟩
  obtain ⟨i, h1, h2⟩ := ((σ.w584281 q).and σ.w647756).exists
  exact Nat.cast_ne_zero.2 (q.1 i).w893713.1.ne_zero (by rw [← h1, e, h2])
theorem w586906 (q : σ.w236753) (χ : Polynomial σ.Q) (a) (hm : χ.Monic) (hc : ∀ i, χ.coeff i ∈ σ.w648184 q ∧ χ.coeff i ∈ σ.w736026 q)
    (h0 : χ.eval a = 0) (h1 : (σ.w736026 q).valuation (χ.derivative.eval a) = 1) : a ∈ σ.w648184 q := by
  obtain ⟨p, h2, h3⟩ := σ.w483560 χ
  have h4 := (eventually_all_finset χ.support).2 fun n _ =>
    ((σ.w310294 q _).1 (hc n).1).and ((σ.w131317 q _).2.2.1 (hc n).2)
  refine (σ.w310294 q a).2 ?_
  filter_upwards [h2, h3 a, h4, (σ.w131317 q _).1.1 h1, σ.w628979, σ.w647756] with i h2 h3 h4 h5 e1 e0
  refine (q.1 i).w442971.2 (p i) _ ?_ (fun n => ?_) (by rw [← h3.1, h0, e0]) (h3.2 ▸ h5)
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, h2.1]
    rcases h2.2 χ.natDegree with h | h <;> rw [hm.coeff_natDegree] at h
    exacts [(one_ne_zero h.2).elim, h.2.trans e1]
  · rcases h2.2 n with h | h
    exacts [h.1 ▸ ⟨zero_mem _, zero_mem _⟩, h.2 ▸ h4 n h.1]
theorem w047238.v585129 {σ : w816080} {a : σ.Q} {D : ℕ} (h : σ.w047238 a D) : 1 ≤ D := h.exists.elim fun _ h =>
  (minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic _).isIntegral).trans_le h
theorem w969818 (Φ : σ.I → ℕ → Prop) (h0 : ∀ᶠ i in σ.U, Φ i 0)
    (h : ∀ m : σ.I → ℕ, (∀ᶠ i in σ.U, Φ i (m i)) → ∀ᶠ i in σ.U, Φ i (m i + 1)) (n : σ.I → ℕ) :
    ∀ᶠ i in σ.U, Φ i (n i) := by
  by_contra e
  have : ∀ᶠ i in σ.U, ∃ m, Φ i m ∧ ¬ Φ i (m + 1) := (h0.and (Ultrafilter.eventually_not.2 e)).mono fun i h =>
    by_contra fun e => h.2 (Nat.rec h.1 (fun m hm => by_contra fun e' => e ⟨m, hm, e'⟩) (n i))
  obtain ⟨m, hm⟩ := this.choice
  exact ((h m (hm.mono fun _ h => h.1)).and hm).exists.elim fun _ h => h.2.2 h.1
theorem _root_.w955610.Over.w516769 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {O : ValuationSubring Ω} (h : Over k O)
    {c : k} (hc : c ≠ 0) : O.valuation (algebraMap k Ω c) = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 (h c)) ?_
  have := (O.valuation_le_one_iff _).2 (h c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 hc)))] at this
theorem _root_.w955610.Over.w060576 {k Ω τ : Type} [Field k] [Field Ω] [Algebra k Ω] {O : ValuationSubring Ω} (h : Over k O)
    {y : τ → Ω} (hy : ∀ i, y i ∈ O) : ∃ p : Ideal (MvPolynomial τ k), p.IsPrime ∧ ∀ P, O.valuation (aeval y P) ≤ 1 ∧
      (P ∈ p ↔ O.valuation (aeval y P) < 1) ∧ (P ∉ p ↔ O.valuation (aeval y P) = 1) := by
  have m : ∀ P : MvPolynomial τ k, aeval y P ∈ O := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => rw [aeval_C]; exact h c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy i)
  refine ⟨(IsLocalRing.maximalIdeal O).comap ((aeval y : _ →ₐ[k] Ω).toRingHom.codRestrict O m), inferInstance, fun P => ?_⟩
  have l := (O.valuation_le_one_iff _).2 (m P)
  have e := O.valuation_lt_one_iff ⟨_, m P⟩
  exact ⟨l, e, (not_congr e).trans (not_lt.trans ⟨l.antisymm, fun e => e.ge⟩)⟩
theorem w251986 (S : w911996 w687479) (x) (n : σ.I → ℕ) : ∀ᶠ i in σ.U, (fun j => σ.rep (σ.w059429 S x n j) i) = S.v987712^[n i] x :=
  (eventually_all.2 fun j => σ.w992459 fun i => S.v987712^[n i] x j).mono fun _ h => funext h
theorem w787471 (S : w911996 w687479) (x) (n : σ.I → ℕ) (q : σ.w236753) (hx : S.v527894 x) : w874281 (σ.w736026 q) (σ.w059429 S x n) = 1 := by
  have e : ∀ m, w874281 (σ.w736026 q) (σ.w059429 S x m) = 1 ↔ ∀ᶠ i in σ.U, w874281 (q.1 i).1 (S.v987712^[m i] x) = 1 := fun m => by
    obtain ⟨a, h1, h2⟩ := σ.w615165 q (σ.w059429 S x m)
    rw [h1, (σ.w131317 q a).1]
    exact eventually_congr ((h2.and (σ.w251986 S x m)).mono fun i h => by rw [← h.1, h.2])
  refine (e n).2 (σ.w969818 (fun i m => w874281 (q.1 i).1 (S.v987712^[m] x) = 1) ((e fun _ => 0).1 ?_) (fun m h =>
    (e fun i => m i + 1).1 ?_) n)
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 (S.w308310 hx 0)
    exact le_antisymm (Finset.sup_le fun j _ => ((σ.w736026 q).valuation_le_one_iff _).2 (σ.w827284 q (x j)))
      (((σ.w827284 q).w516769 hj).ge.trans (Finset.le_sup (f := fun j => (σ.w736026 q).valuation (σ.w059429 S x (fun _ => 0) j))
        (Finset.mem_univ j)))
  · rw [← w039938, (S.w358306 (σ.w424701 S hx.1 m) _ (σ.w827284 q)).1, (e m).2 h, one_pow]
theorem w629809 (S : w911996 w687479) (x) (n : σ.I → ℕ) (D) (q : σ.w236753) (hx : S.v527894 x) (hD : S.v445937 D) (h : S.w767836 D) :
    ∃ P ∈ D, (σ.w736026 q).valuation (aeval (σ.w059429 S x n) P) = 1 := by
  have hS : S.w733139 := fun p hp h => (Nat.cast_ne_zero.2 hp.ne_zero h).elim
  choose G hG using fun D : Ideal S.R => (IsNoetherian.noetherian D : D.FG)
  choose p hp hp' using fun m => (σ.w827284 q).w060576 (y := σ.w059429 S x m) fun j => ((σ.w736026 q).valuation_le_one_iff _).1
    ((Finset.le_sup (f := fun j => (σ.w736026 q).valuation (σ.w059429 S x m j)) (Finset.mem_univ j)).trans_eq (σ.w787471 S x m q hx))
  have e : ∀ m, (∀ D ∈ {D | S.v445937 D ∧ S.w767836 D}, ¬ D ≤ p m) ↔ ∀ᶠ i in σ.U, ∀ D ∈ {D | S.v445937 D ∧ S.w767836 D},
      ∃ P ∈ (G D : Set S.R), (q.1 i).v (aeval (S.v987712^[m i] x) P) = 1 := fun m => by
    rw [eventually_all_finite (S.w107926 hS)]
    refine forall₂_congr fun D _ => ?_
    rw [Ultrafilter.eventually_exists_mem_iff (G D).finite_toSet]
    conv_lhs => rw [← hG D, Submodule.span_le, Set.not_subset]
    refine exists_congr fun P => and_congr_right' (((hp' m P).2.2.trans (σ.w131317 q _).1).trans (eventually_congr ?_))
    exact ((σ.w529034 _ P).and (σ.w251986 S x m)).mono fun i h => by rw [h.1, h.2]
  have := (e n).2 (σ.w969818 (fun i m => ∀ D ∈ {D | S.v445937 D ∧ S.w767836 D}, ∃ P ∈ (G D : Set S.R),
    (q.1 i).v (aeval (S.v987712^[m] x) P) = 1) ((e fun _ => 0).1 fun D hD l => ?_) (fun m h =>
      (e fun i => m i + 1).1 fun D hD l => ?_) n) D ⟨hD, h⟩
  · obtain ⟨P, h1, h2⟩ := Set.not_subset.1 this
    exact ⟨P, h1, (hp' n P).2.2.1 h2⟩
  · obtain ⟨P, h1, h2⟩ := S.w785971 hx hD.1 hD.2
    refine (hp' _ P).2.2.2 ?_ (l h1)
    rw [← (σ.w827284 q).w516769 h2]
    exact congrArg _ (comp_aeval_apply x (Algebra.ofId w687479 σ.Q) P).symm
  · obtain ⟨D', h1, h2, h3⟩ := S.w938872 hS (hp m) (fun P hP => (hp' m P).2.1.2 (by
      rw [RingHom.mem_ker.1 (σ.w424701 S hx.1 m hP), map_zero]; exact zero_lt_one)) hD.1 hD.2 fun P hP =>
        Ideal.mem_comap.2 ((hp' m _).2.1.2 (by
          rw [aeval_bind₁]; exact (congrArg (fun y => (σ.w736026 q).valuation (aeval y P)) (σ.w039938 S x m)).trans_lt
            ((hp' _ P).2.1.1 (l hP))))
    exact (e m).2 h D' ⟨h1, h2⟩ h3

section
variable {ι' B κ : Type} [Fintype ι'] [Fintype B] [Fintype κ]
def w130151 (j : B → σ.Q) (u : B → κ → σ.Q) (c : ℝ≥0∞) : Prop := ∃ f : σ.I → ℝ,
  (∀ᶠ i in σ.U, w621625 (fun β => σ.rep (j β) i) (fun β k => σ.rep (u β k) i) (f i)) ∧ σ.v054060 f ≤ c
theorem w653104 : σ.w130151 (fun _ : Unit => 1) (fun _ (_ : Unit) => 1) 0 := ⟨fun _ => 0, σ.w628979.mono fun i h => by simpa only [h] using w192581,
  by simp [v054060]⟩
theorem w260785 {j : B → σ.Q} {u : B → κ → σ.Q} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ ε : ℝ, 0 < ε → σ.w130151 j u (ENNReal.ofReal ε * c)) : σ.w130151 j u 0 := by
  obtain ⟨f, hf⟩ := σ.v930599 (fun n i (x : ℝ) => w621625 (fun β => σ.rep (j β) i) (fun β k => σ.rep (u β k) i) x ∧
    ∀ m ≤ n, (m + 1 : ℝ) * x ≤ 1 * σ.J i + 0) (fun n n' i x l h => ⟨h.1, fun m hm => h.2 m (hm.trans l)⟩) fun n => by
      have c0 := c.toReal_nonneg
      obtain ⟨f, h1, h2⟩ := h (1 / ((n + 1) * (c.toReal + 1))) (by positivity)
      have h3 : σ.v054060 f < ENNReal.ofReal (1 / (n + 1)) := h2.trans_lt (by
        conv_lhs => rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal c0]
        rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [n.cast_nonneg (α := ℝ)])
      filter_upwards [h1, σ.v338749 h3, σ.w578772.eventually_ge_atTop 0] with i h1 h3 h4
      refine ⟨f i, h1, fun m hm => ?_⟩
      have : (m + 1 : ℝ) * (1 / (n + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_succ hm
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ m + 1)]
  refine ⟨f, (hf 0).mono fun _ h => h.1, not_lt.1 fun l => ?_⟩
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt l.ne' ENNReal.one_ne_top
  have := σ.v277031 (by positivity) zero_le_one ((hf n).mono fun _ h => h.2 n le_rfl)
  rw [w625267, ENNReal.ofReal_one, one_mul] at this
  refine hn.not_ge (le_trans (mul_le_mul_left ?_ _) this)
  rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by linarith)
theorem w532125 {a : ι → σ.Q} (b : ι' → σ.Q) (ha : a ≠ 0) {j : B → σ.Q} {u : B → κ → σ.Q} {c : ℝ≥0∞}
    (hc : σ.w130151 j u c) (r M n : ℕ) {g : σ.Q} (hg : g ≠ 0) (s s' : Set σ.w236753)
    (h0 : ∀ O : ValuationSubring σ.Q, Over w687479 O → ∃ β, O.valuation g * w874281 O a ≤ O.valuation (j β) ^ r * w874281 O b ^ n)
    (h1 : ∀ q ∉ s', ∃ β, (∀ k, (σ.w736026 q).valuation (u β k) = 1) ∧
      (σ.w736026 q).valuation g * w874281 (σ.w736026 q) a ≤ (σ.w736026 q).valuation (j β) ^ r * w874281 (σ.w736026 q) b ^ n)
    (h2 : ∀ q ∈ s, ∃ β, (σ.w736026 q).valuation g * w874281 (σ.w736026 q) a ≤
      (σ.w736026 q).valuation (j β) ^ r * (σ.w736026 q).valuation (σ.w041711 q) ^ (r + M) * w874281 (σ.w736026 q) b ^ n) :
    σ.w868153 a + M * σ.w338154 s ≤ n * σ.w868153 b + r * c + r * σ.w338154 s' := by
  obtain ⟨τ, _, b', e1, -, e2⟩ := σ.w141509 b n
  simp only [← e1, ← w698969 _ g, ← map_pow, ← map_mul] at h0 h1 h2
  rw [← σ.w056427 a hg]
  replace ha := smul_ne_zero hg ha
  generalize g • a = a at h0 h1 h2 ha
  obtain ⟨N, hN, ht⟩ := σ.transfer a b' _ h0
  obtain ⟨f, hf, hc⟩ := hc
  have rj := eventually_all.2 fun β => σ.w244435 (j β) r
  have m := σ.w721350 ((ht.and (hf.and (rj.and ((σ.w940078 ha).and e2)))).mono fun i ⟨ht, hf, rj, ha, e2⟩ =>
    (w200416 (b := fun j => σ.rep (b' j) i) ha hf r M N hN (by simpa only [rj] using ht.1)
      (by simpa only [rj] using ht.2)).trans (add_le_add_left (ENNReal.ofReal_add_le.trans (add_le_add_left
        (ENNReal.ofReal_add_le.trans_eq (congrArg₂ (· + ·) ((congrArg _ e2).trans (ENNReal.ofReal_mul n.cast_nonneg))
          (ENNReal.ofReal_mul r.cast_nonneg))) _)) _))
  rw [w815948, w815948, w815948, w815948, σ.w690343 (natCast_ne_top _), σ.w690343 (natCast_ne_top _),
    σ.w690343 ofReal_ne_top, σ.w690343 ofReal_ne_top, σ.w452297 ofReal_ne_top, add_zero, ← v999886, ← v999886, ← v999886,
    ofReal_natCast, ofReal_natCast] at m
  refine (add_le_add_right (mul_le_mul_right (σ.w465383 _ fun q hq => ?_) _) _).trans (m.trans (add_le_add
    (add_le_add_right (mul_le_mul_right hc _) _) (mul_le_mul_right (σ.w561823 _ fun q hq => by_contra fun e => ?_) _)))
  · obtain ⟨β, h⟩ := h2 q hq
    filter_upwards [(σ.w032694 q _ _ _).1 h, σ.w554532 (j β ^ r) (σ.w041711 q ^ (r + M)), rj, σ.w244435 (σ.w041711 q) (r + M),
      σ.w584281 q] with i h e1 e2 w694113 w033666
    exact ⟨β, by rwa [e1, e2, w694113, w033666] at h⟩
  · obtain ⟨β, hu, h⟩ := h1 q e
    obtain ⟨i, h, hq, e2, hu⟩ := (((σ.w032694 q _ _ _).1 h).and (hq.and (rj.and
      (eventually_all.2 fun k => (σ.w131317 q _).1.1 (hu k))))).exists
    exact hq ⟨β, hu, by rwa [e2] at h⟩
end
theorem w886436 (a : ι → σ.Q) (i : ι) (M : ℕ) (h : a i ≠ 0) : M * σ.w338154 {q | (σ.w736026 q).valuation (a i) ≤
    (σ.w736026 q).valuation (σ.w041711 q) ^ M * w874281 (σ.w736026 q) a} ≤ σ.w868153 a := by
  have l : ∀ O : ValuationSubring σ.Q, O.valuation (a i) ≤ w874281 O a := fun O =>
    Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)
  have v : ∀ O : ValuationSubring σ.Q, w874281 O (fun _ : Unit => (1 : σ.Q)) = 1 := fun O => by simp [w874281]
  simpa [w130340] using σ.w532125 (a := fun _ : Unit => 1) a (fun e => one_ne_zero (congrFun e ())) σ.w653104 0 M 1 h
    _ ∅ (fun O _ => ⟨(), by simpa [v] using l O⟩) (fun q _ => ⟨(), by simpa [v] using l _⟩)
    fun q (hq : q ∈ {q | (σ.w736026 q).valuation (a i) ≤ (σ.w736026 q).valuation (σ.w041711 q) ^ M * w874281 (σ.w736026 q) a}) =>
      ⟨(), by simpa [v] using hq⟩

structure w574571 : Type 1 where
  P : Type
  O : P → ValuationSubring σ.Q
  ϖ : P → σ.Q
  w265173 : P → IntermediateField w687479 σ.Q
  mass : Set P → ℝ≥0∞
  w700363 : ∀ q, Over w687479 (O q)
  w508678 : ∀ q, ϖ q ≠ 0
  w970912 : ∀ q, (O q).valuation (ϖ q) < 1
  discrete : ∀ q, ∀ a ∈ w265173 q, (O q).valuation a < 1 → (O q).valuation a ≤ (O q).valuation (ϖ q)
  w754315 : ∀ q (χ : Polynomial σ.Q) (a), χ.Monic → (∀ i, χ.coeff i ∈ w265173 q ∧ χ.coeff i ∈ O q) → χ.eval a = 0 →
    (O q).valuation (χ.derivative.eval a) = 1 → a ∈ w265173 q
  empty : mass ∅ = 0
  mono : ∀ s s', s ⊆ s' → mass s ≤ mass s'
  union : ∀ s s', mass (s ∪ s') ≤ mass s + mass s'
  w824944 : ∀ a, mass {q | a ∉ w265173 q} ≤ σ.w444202 a
  w985843 : ∀ a D, σ.w047238 a D → σ.w444202 a ≤ D * mass {q | a ∉ w265173 q}
  zero : ∀ (ι : Type) [Fintype ι] (a : ι → σ.Q) (i : ι) (M : ℕ), a i ≠ 0 →
    M * mass {q | (O q).valuation (a i) ≤ (O q).valuation (ϖ q) ^ M * w874281 (O q) a} ≤ σ.w868153 a
  w336717 : ∀ (S : w911996 w687479) (x) (n : σ.I → ℕ) (D) (q), S.v527894 x → S.v445937 D → S.w767836 D →
    ∃ P ∈ D, (O q).valuation (aeval (σ.w059429 S x n) P) = 1
  prim : ∀ (S : w911996 w687479) (x) (n : σ.I → ℕ) (q), S.v527894 x → w874281 (O q) (σ.w059429 S x n) = 1

def v754230 : σ.w574571 where
  P := σ.w236753
  O := σ.w736026
  ϖ := σ.w041711
  w265173 := σ.w648184
  mass := σ.w338154
  w700363 := σ.w827284
  w508678 q := (σ.w840212 q).1
  w970912 q := (σ.w840212 q).2.1
  discrete q := (σ.w840212 q).2.2
  w754315 := σ.w586906
  empty := σ.w543841
  mono := σ.w450563
  union := σ.w430459
  w824944 a := (σ.w528120 a).le
  w985843 a D h := by rw [σ.w528120 a]; exact le_mul_of_one_le_left' (by exact_mod_cast h.v585129)
  zero _ _ a i M h := σ.w886436 a i M h
  w336717 := σ.w629809
  prim := σ.w787471

theorem w200960 (s : ι → Set σ.w236753) (c : ℝ≥0∞) (h : ∀ i, σ.w338154 (s i) ≤ c) : σ.w338154 (⋃ i, s i) ≤ Fintype.card ι * c := by
  classical
  have : ∀ t : Finset ι, σ.w338154 (⋃ i ∈ t, s i) ≤ t.card * c := fun t => by
    induction t using Finset.induction_on with
    | empty => simp [w543841]
    | insert i t hi ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact (σ.w430459 _ _).trans (add_le_add (h i) ih)
  simpa using this Finset.univ
theorem w041572 (s : ι → σ.Q) (h : ∀ i, σ.v721114 (s i)) : σ.w338154 {q | ∃ i, s i ∉ σ.w648184 q} = 0 := by
  rw [Set.setOf_exists]
  simpa using σ.w200960 _ 0 fun i => ((σ.w528120 (s i)).trans (h i).2.1).le
theorem w197649 (s : ι → σ.Q) (h : ∀ a ∈ v343061 s, σ.v721114 a) (h0 : ∀ i, s i ≠ 0) :
    σ.w338154 {q | ∃ i, (σ.w736026 q).valuation (s i) ≠ w874281 (σ.w736026 q) s} ≤ Fintype.card ι * σ.w868153 s := by
  rw [Set.setOf_exists]
  refine σ.w200960 _ _ fun i => ?_
  have h1 := σ.w886436 s i 1 (h0 i)
  rw [Nat.cast_one, one_mul, ← add_zero (σ.w338154 _), ← σ.w041572 (fun j => s i / s j) fun j => h _ ⟨i, j, rfl⟩] at h1
  refine (σ.w450563 _ _ fun q hq => or_iff_not_imp_right.2 fun e => ?_).trans ((σ.w430459 _ _).trans h1)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => (σ.w736026 q).valuation (s i)
  have p := zero_lt_iff.2 ((map_ne_zero (σ.w736026 q).valuation).2 (h0 j))
  have := (σ.w840212 q).2.2 (s i / s j) (not_not.1 fun e' => e ⟨j, e'⟩) (by
    rw [map_div₀, div_lt_one₀ p, ← hj]
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => (σ.w736026 q).valuation (s i)) (Finset.mem_univ i)) hq)
  rwa [map_div₀, div_le_iff₀ p, ← hj, ← pow_one ((σ.w736026 q).valuation (σ.w041711 q))] at this
theorem w702385 (s : ι → σ.Q) (h : ∀ i, σ.v721114 (s i)) : σ.w338154 {q | ∃ i, s i ∉ σ.w648184 q} = 0 := σ.w041572 s h
end w816080

end
end w955610
