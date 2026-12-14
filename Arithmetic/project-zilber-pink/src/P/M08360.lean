import P.M09462
import P.M45529
import P.M30362

set_option autoImplicit false
noncomputable section
namespace w399838.w624951.w105176
open Matrix MvPolynomial w581521 w399838.w060607 Filter
open w581521.v783488.w505966 (w683382)
open w581521.H.w314652 (w340002 w844245)
variable {R : ℕ}

theorem w425031 {ι : Type} [Fintype ι] {J : Matrix ι ι ℂ} {u : ι → ℂ} {μ : ℂ} (l : Fintype.card ι ≤ R) (h : ∀ i j, w123946 R (J i j))
    (e : J *ᵥ u = μ • u) (z : u ≠ 0) : w123946 (w857491^[5] R) μ := by
  classical
  obtain ⟨i₀, z⟩ := Function.ne_iff.1 z
  have l' := (l.trans (w962675 R)).trans (w962675 _)
  let w : (ι × ι → Fin (w857491 R + 1)) × ι → ℂ := fun a => u a.2 / u i₀ * w957165 (w857491 R) (fun p : ι × ι => J p.1 p.2) a.1
  refine v522024.w942729 (B := w857491 (w857491 (w857491 R))) (v := w) (i₀ := (0, i₀)) (fun ⟨a, i⟩ => ?_) (by simp only [w, w646291, div_self z, mul_one])
    (w857491 R).factorial_pos ((w414567 _).trans (w962675 _)) ((Fintype.card_prod _ _).trans_le
      (v904578 (w017750 ((Fintype.card_prod _ _).trans_le (v904578 l l))) l'))
  convert (w060607.L.v078602 fun j (_ : j ∈ Finset.univ) => (w802733 (c := fun p : ι × ι => J p.1 p.2) (k := (i, j)) (w758391 (h i j) (w962675 R)) a).v987712
    (z := u j / u i₀) fun b => w060607.L.v929462 (v := w) (b, j)).mono (B' := w857491 (w857491 (w857491 R))) (by simpa using v904578 l' le_rfl) using 1
  have : μ * u i = ∑ j, J i j * u j := (congrFun e i).symm
  simp only [w]
  rw [mul_assoc, ← mul_assoc μ, ← mul_div_assoc, this, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem w431552 {ι : Type} [Fintype ι] {J : Matrix ι ι ℂ} {μ : ℂ} (b : w524132 R) (l : Fintype.card ι ≤ R) (h : ∀ i j, w123946 R (J i j))
    (m : w123946 R μ) : w671894 (A 1 R) fun u : ι → ℂ => J *ᵥ u = μ • u := fun _ u _ u' q k => funext fun i => by
  have r : 2 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  have p : ∀ c j, w123946 R c → v071449 (w857491^[8] R) (C c * X (j, ()) : MvPolynomial (ι × Unit) ℂ) := fun c j a =>
    w234773 (by simpa using l) (w907492 a) (w913296 (by omega) _) r
  have e : ∀ u : ι → ℂ, (J *ᵥ u) i = (μ • u) i ↔ eval (fun j : ι × Unit => u j.1) (∑ j, C (J i j) * X (j, ())) =
      eval (fun j : ι × Unit => u j.1) (C μ * X (i, ())) := fun u => by simp [mulVec, dotProduct]
  exact (e u').2 ((q _ _ (w172116 (w530893 (R := w857491^[8] R) (l.trans (w180749 _ _)) fun j _ => p _ j (h i j)) (w461592 (k := 12) b))
    (w172116 (p μ i m) (w461592 b))).1 ((e u).1 (congrFun k i)))
theorem w935132 {N : ℕ} (T : w427199 N ℂ) (s : ℂ) (v : Fin N → ℂ) : w683382 1 0 T *ᵥ Fin.cons s v = Fin.cons s (T *ᵥ v) := by
  funext i
  cases i using Fin.cases <;> simp [w683382, mulVec, dotProduct, Fin.sum_univ_succ]
theorem w648953 (w382967 : K.w681475) (R N : ℕ) (J W : w427199 (N + 1) ℂ) (T : w427199 N ℂ) (b : w524132 R) (n : N < R) (w513829 : ∀ i j, w123946 R (J i j))
    (h0 : ∀ i, w123946 R (W i 0)) (hW : W.det ≠ 0) (e : J * W = W * w683382 1 0 T) (top : ⨆ μ, Module.End.eigenspace T.mulVecLin μ = ⊤)
    (h1 : (T - 1).det ≠ 0) : ∃ (P : w427199 N ℂ) (Λ : Fin N → ℂ), P.det ≠ 0 ∧ T * P = P * diagonal Λ ∧ (∀ a, w123946 (A 30 R) (Λ a)) ∧
      ∀ i j, w123946 (A 30 R) ((W * w683382 1 0 P) i j) := by
  have w842588 := mulVec_injective_of_det_ne_zero hW
  have n : Fintype.card (Fin (N + 1)) ≤ R := (Fintype.card_fin _).trans_le n
  have sp : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val :
      {v : Fin N → ℂ // ∃ μ : ℂ, w123946 (A 30 R) μ ∧ T *ᵥ v = μ • v ∧ ∀ i, w123946 (A 30 R) ((W *ᵥ Fin.cons 0 v) i)} → _)) := by
    refine top.ge.trans (iSup_le fun μ v w573381 => ?_)
    replace w573381 : T *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.1 w573381
    by_cases z : v = 0
    · exact z ▸ zero_mem _
    have m1 : μ ≠ 1 := fun c => z (eq_zero_of_mulVec_eq_zero h1 (by rw [sub_mulVec, w573381, c, one_smul, one_mulVec, sub_self]))
    have k : J *ᵥ W *ᵥ Fin.cons 0 v = μ • W *ᵥ Fin.cons 0 v := by
      rw [mulVec_mulVec, e, ← mulVec_mulVec, w935132, w573381, ← mulVec_smul]
      exact congrArg _ (funext (Fin.cases (mul_zero μ).symm fun _ => rfl))
    have al : w123946 (A 1 R) μ := w758391 (w425031 n w513829 k fun c => z (funext fun i => congrFun (eq_zero_of_mulVec_eq_zero hW c) i.succ)) (w461592 b)
    let π := LinearMap.funLeft ℂ ℂ (Fin.succ (n := N)) ∘ₗ W⁻¹.mulVecLin
    have hπ : ∀ s x, π (W *ᵥ Fin.cons s x) = x := fun s x => by
      show (W⁻¹ *ᵥ W *ᵥ Fin.cons s x) ∘ Fin.succ = x
      rw [mulVec_mulVec, nonsing_inv_mul _ hW.isUnit, one_mulVec]; rfl
    rw [← hπ 0 v]
    have r := w214441 1 R
    have r' := r.trans (w214441 1 _)
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ ((w382967 _ _ (Module.End.eigenspace J.mulVecLin μ) (le_trans b r')
      (n.trans r') fun w a w' a' q h => Module.End.mem_eigenspace_iff.2 (w431552 (le_trans b r) (n.trans r) (fun i j => w758391 (w513829 i j) r) al
        w a w' a' q (Module.End.mem_eigenspace_iff.1 h))).le (Module.End.mem_eigenspace_iff.2 k)))
    rintro u ⟨k', a⟩
    replace k' : J *ᵥ u = μ • u := Module.End.mem_eigenspace_iff.1 k'
    obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det W).2 hW.isUnit) u
    rw [← Fin.cons_self_tail x] at hx
    rw [← hx, mulVec_mulVec, e, ← mulVec_mulVec, w935132, ← mulVec_smul] at k'
    rw [show x 0 = 0 from by_contra fun c => m1 (mul_left_eq_self₀.1 (congrFun (w842588 k') 0).symm |>.resolve_right c)] at hx
    refine Submodule.subset_span ⟨⟨Fin.tail x, μ, w758391 al (w894628 (by omega) R), funext fun i => congrFun (w842588 k') i.succ, fun i => ?_⟩,
      (hπ 0 _).symm.trans (congrArg π hx)⟩
    rw [hx]
    rw [w400815, w400815] at a
    exact w758391 (a (i, ())) (w894628 (by omega) R)
  obtain ⟨κ, a, -, s, li⟩ := exists_linearIndependent' ℂ (Subtype.val :
    {v : Fin N → ℂ // ∃ μ : ℂ, w123946 (A 30 R) μ ∧ T *ᵥ v = μ • v ∧ ∀ i, w123946 (A 30 R) ((W *ᵥ Fin.cons 0 v) i)} → _)
  have ε := ((Module.Basis.mk li (sp.trans s.ge)).indexEquiv (Pi.basisFun ℂ (Fin N))).symm
  choose Λ l1 w079641 w166225 using fun k => (a (ε k)).2
  refine ⟨of fun i k => (a (ε k)).1 i, Λ, ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1
    (li.comp ε ε.injective))).ne_zero, Matrix.ext fun i k => ?_, l1, fun i j => ?_⟩
  · rw [mul_diagonal, mul_comm _ (Λ k)]
    exact congrFun (w079641 k) i
  · cases j using Fin.cases with
    | zero => simpa [mul_apply, Fin.sum_univ_succ, w683382] using w758391 (h0 i) (w214441 30 R)
    | succ k => simpa [mul_apply, Fin.sum_univ_succ, w683382, mulVec, dotProduct] using w166225 k i

section
variable {V : ValuationSubring ℂ} {p N : ℕ}
theorem w569478 (c : ℤ) : V.valuation c ≤ 1 := (V.valuation_le_one_iff _).2 (intCast_mem V c)
theorem w687516 (c : ℕ) : V.valuation c ≤ 1 := (V.valuation_le_one_iff _).2 (natCast_mem V c)
theorem w985925 (h : p ∣ N) (e : V.valuation N = 1) : V.valuation p = 1 := by
  obtain ⟨q, rfl⟩ := h
  rw [Nat.cast_mul, map_mul] at e
  exact (w687516 p).antisymm (e.ge.trans (mul_le_of_le_one_right' (w687516 q)))
theorem w427383 (h : p.Coprime N) (l : V.valuation p < 1) : V.valuation N = 1 := (w687516 N).eq_of_not_lt fun k => by
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have e : (a * p + b * N : ℂ) = 1 := by exact_mod_cast e
  have := V.valuation.map_add_lt (x := a * p) (y := b * N) ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' (w569478 a)).trans_lt l))
    ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' (w569478 b)).trans_lt k))
  simp [e] at this
theorem v176317 (h : ∀ p : ℕ, p.Prime → V.valuation p = 1) (z : 0 < N) : V.valuation N = 1 := by
  induction N using induction_on_primes with
  | zero => omega
  | one => simp
  | prime_mul p a k ih => rw [Nat.cast_mul, map_mul, h p k, ih (Nat.pos_of_mul_pos_left z), mul_one]
theorem w944199 (h : p.Prime) : ∃ V : ValuationSubring ℂ, V.valuation p < 1 := by
  obtain ⟨V, -, k⟩ := (Ideal.span {(p : (⊥ : Subring ℂ))}).image_subset_nonunits_valuationSubring (Ideal.span_singleton_ne_top fun u => by
    obtain ⟨⟨_, m⟩, e⟩ := u.exists_right_inv
    obtain ⟨n, rfl⟩ := Subring.mem_bot.1 m
    have e : (p * n : ℂ) = 1 := congrArg Subtype.val e
    exact h.not_dvd_one (Int.natCast_dvd_natCast.1 (Dvd.intro n (by exact_mod_cast e))))
  exact ⟨V, V.mem_nonunits_iff.1 (k ⟨_, Ideal.mem_span_singleton_self _, rfl⟩)⟩
end
def v687841 {Ω : Type} (O : Ω → ValuationSubring ℂ) : Filter Ω :=
  ⟨{s | ∃ N : ℕ, 0 < N ∧ ∀ ω, (O ω).valuation N = 1 → ω ∈ s}, ⟨1, one_pos, fun _ _ => trivial⟩,
    fun ⟨N, p, k⟩ l => ⟨N, p, fun ω e => l (k ω e)⟩, fun ⟨N, p, k⟩ ⟨N', p', k'⟩ => ⟨N * N', Nat.mul_pos p p', fun ω e =>
      ⟨k ω (w985925 (dvd_mul_right N N') e), k' ω (w985925 (dvd_mul_left N' N) e)⟩⟩⟩
variable {σ : Type} [Fintype σ] {𝓕 : Set ((σ → ℂ) → ℂ)} {f g : (σ → ℂ) → ℂ}
theorem w384715 (h : w704041 ℂ R f) : ∃ P : MvPolynomial σ w340002, ∀ x, f x = aeval x P := by
  obtain ⟨P, p, e⟩ := h ()
  obtain ⟨P, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap w340002 ℂ) (x := P)).2 fun c k => by
    obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 k
    obtain ⟨Q, q, -, -, z⟩ := p.2 μ
    exact ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨Q, q, z⟩)⟩, rfl⟩
  exact ⟨rename (Prod.fst : σ × Unit → σ) P, fun x => ((e x).trans (eval_map _ _ _)).trans (aeval_rename _ x P).symm⟩
theorem v642218 (hP : ∀ f ∈ insert g 𝓕, w704041 ℂ R f) (h : ∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (∀ f ∈ 𝓕, f x = 0) → g x = 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ V : ValuationSubring ℂ, V.valuation N = 1 →
      ∀ x, (∀ i, x i ∈ V) → (∀ f ∈ 𝓕, V.valuation (f x) < 1) → V.valuation (g x) < 1 := by
  obtain ⟨G, hG⟩ := w384715 (hP g (.inl rfl))
  obtain ⟨N, w314287, k⟩ := w844245 (Ω := {ω : ValuationSubring ℂ × (σ → ℂ) // (∀ i, ω.2 i ∈ ω.1) ∧ ∀ f ∈ 𝓕, ω.1.valuation (f ω.2) < 1})
    (v687841 (·.1.1)) (·.1.1) (·.1.2) (fun N p => ⟨N, p, fun _ e => e⟩) (·.2.1) G fun x k => by
      rw [← map_eq_zero (algebraMap w340002 ℂ), ← aeval_algebraMap_apply, ← hG]
      refine h _ (fun i => mem_algebraicClosure_iff.1 (x i).2) fun f m => ?_
      obtain ⟨P, e⟩ := w384715 (hP f (.inr m))
      rw [e, aeval_algebraMap_apply, k P (.of_forall fun ω => e _ ▸ ω.2.2 f m), map_zero]
  exact ⟨N, w314287, fun V e x a c => (congrArg V.valuation (hG x)).trans_lt (k ⟨(V, x), a, c⟩ e)⟩
theorem w269440 (w296653 : K.w570464) (b : w524132 R) (n : Fintype.card σ ≤ R) (hP : ∀ f ∈ insert g 𝓕, w704041 ℂ R f) : w497769 (A 1 R) fun V (_ : Unit) =>
    ∀ x, (∀ i, x i ∈ V) → (∀ f ∈ 𝓕, V.valuation (f x) < 1) → V.valuation (g x) < 1 := fun V _ V' _ q s x' a c => by
  have r : 1 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  have one : v071449 R (C 1 : MvPolynomial (v405338.ι ℂ (σ → ℂ)) ℂ) := w907492 (by simpa using w511838 (K := ℂ) (c := 1) (by simpa using r) r)
  have e1 : ∀ x : σ → ℂ, ev (K := ℂ) x (C 1) = 1 := fun x => eval_C 1
  obtain ⟨x, q⟩ := w296653 Unit (σ → ℂ) R b ((Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))).trans_le (Nat.zero_le R))
    ((Fintype.card_congr (Equiv.prodPUnit σ)).trans_le n) V' () V () (fun P Q p p' => (q P Q p p').symm) x'
  replace q : ∀ P Q, v071449 R P → v071449 R Q → (V'.1.valuation (ev x' P) ≤ V'.1.valuation (ev x' Q) ↔
    V.1.valuation (ev x P) ≤ V.1.valuation (ev x Q)) := w831394 q
  have t : ∀ f ∈ insert g 𝓕, V'.1.valuation (f x') < 1 ↔ V.1.valuation (f x) < 1 := fun f m => by
    obtain ⟨P, p, e⟩ := hP f m ()
    replace e : ∀ x, ev x P = f x := fun x => (e x).symm
    simpa only [e, e1, Valuation.map_one, not_le] using (q _ _ one p).not
  refine (t g (.inl rfl)).2 (s x (fun i => ?_) fun f m => (t f (.inr m)).1 (c f m))
  obtain ⟨P, p, e⟩ : ∃ P, v071449 R P ∧ ∀ x : σ → ℂ, ev (K := ℂ) x P = x i :=
    ⟨X (i, ()), w913296 r _, fun x => eval_X (f := v405338.e (K := ℂ) x) (i, ())⟩
  have := q _ _ p one
  simp only [e, e1, Valuation.map_one, ValuationSubring.valuation_le_one_iff] at this
  exact this.1 (a i)
theorem w749072 (w296653 : K.w570464) (v1 : K.w844658) (b : w524132 R) (n : Fintype.card σ ≤ R) (hP : ∀ f ∈ insert g 𝓕, w704041 ℂ R f)
    (h : ∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (∀ f ∈ 𝓕, f x = 0) → g x = 0) (O : ValuationSubring ℂ)
    (o : O.valuation ((A 9 R).factorial : ℂ) = 1) :
    ∀ x, (∀ i, x i ∈ O) → (∀ f ∈ 𝓕, O.valuation (f x) < 1) → O.valuation (g x) < 1 := by
  obtain ⟨N, w314287, hN⟩ := v642218 hP h
  have w085426 := v1 _ _ (le_trans b (w214441 1 R)) (w269440 w296653 b n hP) fun c => by
    obtain ⟨p, l, k⟩ := Nat.exists_infinite_primes (c + N + 1)
    obtain ⟨V, v⟩ := w944199 k
    exact ⟨p, k, by omega, V, v, hN V (w427383 (k.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt w314287 (by omega))) v)⟩
  have l := w894628 (show 1 ≤ 9 by omega) R
  generalize A 1 R = a at w085426 l
  generalize A 9 R = a' at o l
  by_cases c : ∀ p : ℕ, p.Prime → O.valuation p = 1
  · exact hN O (v176317 c w314287)
  obtain ⟨p, c⟩ := not_forall.1 c
  obtain ⟨k, c⟩ := Classical.not_imp.1 c
  exact w085426 p k (not_le.1 fun u => c (w985925 (Nat.dvd_factorial k.pos (u.trans l)) o)) O ((w687516 p).lt_of_ne c)

end w399838.w624951.w105176
