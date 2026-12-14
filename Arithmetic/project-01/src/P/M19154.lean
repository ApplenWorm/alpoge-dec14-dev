import P.M69038

set_option autoImplicit false
noncomputable section
namespace w803620
open IntermediateField GT w955610 w740347.w196953.J Submodule Set
variable {k K Ω σ τ ι : Type} [Field k] [Field K] [Field Ω] [Algebra k K]
theorem w684624 (k K : Type) [Field k] [Field K] [Algebra k K] [CharZero k] : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
section
variable [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K]
theorem v021549.trans (a : v021549 k Ω) (b : v021549 Ω K) : v021549 k K :=
  have := fg_top_iff.1 a
  have := fg_top_iff.1 b
  fg_top_iff.2 (.comp k Ω K)
variable (Ω) in
theorem v021549.top (a : v021549 k K) : v021549 Ω K :=
  have := fg_top_iff.1 a
  fg_top_iff.2 (.of_comp k Ω K)
theorem w398686 {t : τ → Ω} {y : σ → K} (a : IsTranscendenceBasis k t) (b : IsTranscendenceBasis Ω y) :
    IsTranscendenceBasis k (Sum.elim (algebraMap Ω K ∘ t) y) := by
  have := (a.sumElim_comp b).comp_equiv (Equiv.sumComm τ σ)
  convert this using 1
  ext (i | i) <;> rfl
theorem w927134.v105279 {O : ValuationSubring K} (h : w927134 Ω O) : w927134 k O := ⟨h.1, fun c => IsScalarTower.algebraMap_apply k Ω K c ▸ h.2 _⟩
end
theorem v021549.fin (f : v021549 k K) [Algebra.IsAlgebraic k K] : FiniteDimensional k K :=
  have := fg_top_iff.1 f
  Algebra.finite_of_essFiniteType_of_isAlgebraic
theorem w975473 [Fintype ι] (O : ValuationSubring K) (b : ι → K) (i : ι) : O.valuation (b i) ≤ w874281 O b :=
  Finset.le_sup (f := fun i => O.valuation (b i)) (Finset.mem_univ i)
section
variable [Fintype ι] (b : ι → K) (O : ValuationSubring K)
theorem w017923 : 1 ≤ ht b O := le_max_left _ _
theorem w414510 : 0 < ht b O := zero_lt_one.trans_le (w017923 b O)
theorem w647261 (i : ι) : O.valuation (b i) ≤ ht b O := (w975473 O b i).trans (le_max_right _ _)
variable {b O}
theorem w161048 {γ : O.ValueGroup} (h : 1 ≤ γ) (h' : ∀ i, O.valuation (b i) ≤ γ) : ht b O ≤ γ := max_le h (Finset.sup_le fun i _ => h' i)
theorem w942054 [Fintype τ] {b' : τ → K} (h : range b ⊆ range b') : ht b O ≤ ht b' O := w161048 (w017923 _ _) fun i => by
  obtain ⟨j, e⟩ := h ⟨i, rfl⟩
  exact e ▸ w647261 b' O j
variable (b O) in
theorem w549013 : ∃ β ∈ insert 1 (range b), β ≠ 0 ∧ O.valuation β = ht b O := by
  obtain ⟨β, m, h⟩ := exists_max_image (insert 1 (range b)) O.valuation ((finite_range b).insert 1) ⟨1, .inl rfl⟩
  have e : O.valuation β = ht b O := le_antisymm (by
    rcases m with rfl | ⟨i, rfl⟩
    exacts [(map_one _).trans_le (w017923 _ _), w647261 b O i]) (w161048 ((map_one _).ge.trans (h 1 (.inl rfl))) fun i => h _ (.inr ⟨i, rfl⟩))
  exact ⟨β, m, O.valuation.pos_iff.1 (e ▸ w414510 b O), e⟩
end
variable [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} {O : ValuationSubring K} {m m' : ℕ} {g g' : K} {γ γ' : O.ValueGroup}
theorem w387038.fin (h : w387038 z D) : FiniteDimensional (adjoin k (range z)) K :=
  have := h.tb.isAlgebraic_field
  (v021549.top _ h.fg).fin
theorem w387038.v709014 [CharZero k] (h : w387038 z D) : Algebra.IsSeparable (adjoin k (range z)) K :=
  have := h.tb.isAlgebraic_field
  have := w684624 k (adjoin k (range z))
  inferInstance
theorem w588642.v224196 (a : w588642 D O m g γ) (b : w588642 D O m' g' γ') : ∃ u : σ → K, (∀ i, u i ∈ O) ∧ O.valuation g ≤ γ * O.valuation (w707046 D u) ^ m ∧
    O.valuation g' ≤ γ' * O.valuation (w707046 D u) ^ m' := by
  obtain ⟨u, p, q⟩ := a
  obtain ⟨u', p', q'⟩ := b
  rcases le_total (O.valuation (w707046 D u)) (O.valuation (w707046 D u')) with l | l
  exacts [⟨u', p', q.trans (mul_le_mul' le_rfl (pow_le_pow_left' l _)), q'⟩, ⟨u, p, q, q'.trans (mul_le_mul' le_rfl (pow_le_pow_left' l _))⟩]
theorem w588642.add (a : w588642 D O m g γ) (b : w588642 D O m g' γ) : w588642 D O m (g + g') γ :=
  (a.v224196 b).imp fun _ h => ⟨h.1, O.valuation.map_add_le h.2.1 h.2.2⟩
theorem w588642.mul (a : w588642 D O m g γ) (b : w588642 D O m' g' γ') : w588642 D O (m + m') (g * g') (γ * γ') :=
  (a.v224196 b).imp fun _ h => ⟨h.1, by rw [map_mul, pow_add, mul_mul_mul_comm]; exact mul_le_mul' h.2.1 h.2.2⟩
theorem w588642.mono (a : w588642 D O m g γ) (l : γ ≤ γ') : w588642 D O m g γ' := a.imp fun _ h => ⟨h.1, h.2.trans (mul_le_mul' l le_rfl)⟩
theorem w622566 : w588642 D O 0 g γ ↔ O.valuation g ≤ γ := ⟨fun ⟨_, _, h⟩ => by simpa using h, fun h => ⟨0, fun _ => O.zero_mem, by simpa using h⟩⟩
theorem w588642.smul (a : w588642 D O m g γ) (l : O.valuation g' * γ ≤ γ') : w588642 D O m (g' * g) γ' := by
  simpa using ((w622566.2 le_rfl).mul a).mono l
theorem w588642.pow (a : w588642 D O m g γ) (n : ℕ) : w588642 D O (n * m) (g ^ n) (γ ^ n) := by
  induction n with
  | zero => simpa using w622566.2 (map_one _).le
  | succ n h => simpa only [pow_succ, Nat.succ_mul] using h.mul a
theorem w611169 (s : Finset ι) {m : ι → ℕ} {g : ι → K} {γ : ι → O.ValueGroup} (h : ∀ i ∈ s, w588642 D O (m i) (g i) (γ i)) :
    w588642 D O (∑ i ∈ s, m i) (∏ i ∈ s, g i) (∏ i ∈ s, γ i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using w622566.2 (map_one _).le
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.prod_cons, Finset.prod_cons]
    exact (h i (Finset.mem_cons_self _ _)).mul (ih fun j l => h j (Finset.mem_cons_of_mem l))
variable (D m γ) in
def w404386 (F : Type) [Field F] [Algebra F K] (o : Over F O) : Submodule F K where
  carrier := {g | w588642 D O m g γ}
  add_mem' := w588642.add
  zero_mem' := ⟨0, fun _ => O.zero_mem, by simp⟩
  smul_mem' c g h := (Algebra.smul_def c g).symm ▸ w588642.smul h (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o c)))
section
variable {F : Type} [Field F] [Algebra F K] {o : Over F O} {U U' : Submodule F K}
theorem w610450 (a : U ≤ w404386 D m γ F o) (b : U' ≤ w404386 D m' γ' F o) : U * U' ≤ w404386 D (m + m') (γ * γ') F o := mul_le.2 fun _ p _ q => w588642.mul (a p) (b q)
theorem w601208 (a : U ≤ w404386 D m γ F o) (n : ℕ) : U ^ n ≤ w404386 D (n * m) (γ ^ n) F o := by
  induction n with
  | zero => simpa using show (1 : K) ∈ w404386 D 0 1 F o from w622566.2 (map_one _).le
  | succ n h => simpa only [pow_succ, Nat.succ_mul] using w610450 h a
end
variable (D m) in
def w296947 (w : ∀ O : ValuationSubring K, O.ValueGroup) : Submodule k K := ⨅ (O) (h : w927134 k O), w404386 D m (w O) k h.2
theorem w106561 {w : ∀ O : ValuationSubring K, O.ValueGroup} : g ∈ w296947 D m w ↔ w161820 D m w g := by
  simp only [w296947, Submodule.mem_iInf]; rfl
section
variable {R L κ I : Type} [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Algebra k L] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Fintype I] [DecidableEq I]
  {t : τ → Ω} {y : κ → R} {j : I → R →ₐ[Ω] L} {c c' l l' : ℕ} {b : Fin l → Ω} {b' : Fin l' → Ω} {f : L}
variable (k t y j m c b) in
def w544286 : Submodule k L := ⨅ (D) (_ : w387038 (k := k) (Z t y j) D), w296947 D m fun O => ht (algebraMap Ω L ∘ b) O ^ c
theorem w228733 : f ∈ w544286 k m t y j c b ↔ w767388 k t y j m c b f := by
  simp only [w544286, Submodule.mem_iInf, w106561]; rfl
theorem w767388.mono (h : w767388 k t y j m c b f) (p : c ≤ c') (q : range b ⊆ range b') : w767388 k t y j m c' b' f := fun D a O o =>
  (h D a O o).mono ((pow_le_pow_left' (w942054 (by rw [range_comp, range_comp]; exact image_mono q)) _).trans (pow_le_pow_right₀ (w017923 _ _) p))
end
theorem w387038.v929462 [CharZero k] [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K] [Fintype τ] [DecidableEq τ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : σ → K}
    {D' : τ ⊕ σ → Derivation k K K} (a : w387038 t D₀) (b : w387038 (Sum.elim (algebraMap Ω K ∘ t) y) D') (c : Ω) :
    (∀ i, D' (.inl i) (algebraMap Ω K c) = algebraMap Ω K (D₀ i c)) ∧ ∀ i, D' (.inr i) (algebraMap Ω K c) = 0 := by
  have := a.v709014
  have h := fun i => v113546 a.dual (IsScalarTower.toAlgHom k Ω K) (D' i) c
  have e : ∀ i j, D' i (algebraMap Ω K (t j)) = if i = .inl j then 1 else 0 := fun i j => b.dual i (.inl j)
  exact ⟨fun i => (h _).trans (by simp [e]), fun i => (h _).trans (by simp [e])⟩
theorem w346913 [Finite ι] (x : ι → K) : (v657442 k x).FG := fg_span (finite_range x)
theorem w267339 [Finite ι] (d : σ → K → K) (x : ι → K) (θ : K) (a w : ℕ) : (w467740 k d x θ a w).FG :=
  ((fg_span_singleton _).mul ((w346913 _).pow _)).mul ((w346913 _).pow _)
end w803620
