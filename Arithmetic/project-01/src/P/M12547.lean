module
public import P.M04514

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

section Matching

open CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K] {A : w864268 K} {σ : K →+* ℂ} {L : Type} [Field L]
  {i : L →+* ℂ} {τ : Matrix (Fin A.dim) (Fin A.dim) ℂ} [(w798904 L i τ M).IsPrime]
  {ψ : (Fin A.dim → ℂ) → A.v566686 σ}

variable (M A i τ ψ) in
def w545039 (f : A.v777681) (x : w652148 M L i τ) : Prop :=
  ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
    ∃ h : (Fin A.dim → ℂ) → ℂ, A.w754741 ψ f h V ∧ w988929 M i τ x h V

variable {f f' : A.v777681} {x x' : w652148 M L i τ}

theorem w545039.eq (w706694 : w581263) (hτ : w137641 τ)
    (hx : w545039 M A i τ ψ f x) (hx' : w545039 M A i τ ψ f x') : x = x' := by
  obtain ⟨V, -, hV, w713276, h, hf, hc⟩ := hx Set.univ isOpen_univ Set.univ_nonempty
  obtain ⟨V', w527709, hV', hne', h', hf', hc'⟩ := hx' V hV w713276
  exact ((hc.mono w527709).congr ((hf.mono A ψ w527709).v633342 A ψ hf')).eq w706694 hτ hV' hne' hc'

theorem w545039.add (hx : w545039 M A i τ ψ f x) (hx' : w545039 M A i τ ψ f' x') :
    w545039 M A i τ ψ (f + f') (x + x') := by
  intro V₀ w846249 w776291
  obtain ⟨V, w430636, hV, w713276, h, hf, hc⟩ := hx V₀ w846249 w776291
  obtain ⟨V', w527709, hV', hne', h', hf', hc'⟩ := hx' V hV w713276
  exact ⟨V', w527709.trans w430636, hV', hne', h + h', (hf.mono A ψ w527709).add A ψ hf',
    (hc.mono w527709).add hne' hc'⟩

theorem w545039.mul (hx : w545039 M A i τ ψ f x) (hx' : w545039 M A i τ ψ f' x') :
    w545039 M A i τ ψ (f * f') (x * x') := by
  intro V₀ w846249 w776291
  obtain ⟨V, w430636, hV, w713276, h, hf, hc⟩ := hx V₀ w846249 w776291
  obtain ⟨V', w527709, hV', hne', h', hf', hc'⟩ := hx' V hV w713276
  exact ⟨V', w527709.trans w430636, hV', hne', h * h', (hf.mono A ψ w527709).mul A ψ hf',
    (hc.mono w527709).mul hc'⟩

theorem w317185 [Algebra K L] (w249225 : i.comp (algebraMap K L) = σ) (k : K) :
    w545039 M A i τ ψ (algebraMap K A.v777681 k) (algebraMap L _ (algebraMap K L k)) :=
  fun V₀ w846249 w776291 => ⟨V₀, subset_rfl, w846249, w776291, fun _ => σ k, A.w503452 ψ k V₀,
    (w530802 M i τ (algebraMap K L k) V₀).congr fun z _ => by rw [← w249225]; rfl⟩

theorem w545039.w181075 : ∀ (m : ℕ) (f : Fin m → A.v777681)
    (x : Fin m → w652148 M L i τ), (∀ k, w545039 M A i τ ψ (f k) (x k)) →
    ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
      ∃ h : Fin m → (Fin A.dim → ℂ) → ℂ,
        ∀ k, A.w754741 ψ (f k) (h k) V ∧ w988929 M i τ (x k) (h k) V := by
  intro m
  induction m with
  | zero =>
    intro f x _ V₀ w846249 w776291
    exact ⟨V₀, subset_rfl, w846249, w776291, fun _ _ => 0, fun k => k.elim0⟩
  | succ m ih =>
    intro f x hx V₀ w846249 w776291
    obtain ⟨V, w430636, hV, w713276, h, hh⟩ :=
      ih (fun k => f k.castSucc) (fun k => x k.castSucc) (fun k => hx _) V₀ w846249 w776291
    obtain ⟨V', w527709, hV', hne', h', hf', hc'⟩ := hx (Fin.last m) V hV w713276
    refine ⟨V', w527709.trans w430636, hV', hne', Fin.lastCases h' h, fun k => ?_⟩
    induction k using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last] using ⟨hf', hc'⟩
    | cast k =>
      simpa only [Fin.lastCases_castSucc] using ⟨(hh k).1.mono A ψ w527709, (hh k).2.mono w527709⟩

variable (M A i τ ψ) in
def w917340 (x : w652148 M L i τ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.v777681),
    ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
      ∃ h : Fin n → (Fin A.dim → ℂ) → ℂ, (∀ k, A.w754741 ψ (f k) (h k) V) ∧
        w988929 M i τ x (fun z => ∑ k, i (a k) * h k z) V

theorem w540109 (ℓ : L) : w917340 M A i τ ψ (algebraMap L _ ℓ) :=
  ⟨1, fun _ => ℓ, fun _ => 1, fun V₀ w846249 w776291 => ⟨V₀, subset_rfl, w846249, w776291, fun _ _ => 1,
    fun _ => by simpa using A.w503452 ψ (1 : K) V₀,
    (w530802 M i τ ℓ V₀).congr fun z _ => by simp⟩⟩

theorem w917340.add (hx : w917340 M A i τ ψ x) (hx' : w917340 M A i τ ψ x') :
    w917340 M A i τ ψ (x + x') := by
  obtain ⟨n, a, f, hf⟩ := hx
  obtain ⟨m, a', f', hf'⟩ := hx'
  refine ⟨n + m, Fin.append a a', Fin.append f f', fun V₀ w846249 w776291 => ?_⟩
  obtain ⟨V, w430636, hV, w713276, h, hh, hc⟩ := hf V₀ w846249 w776291
  obtain ⟨V', w527709, hV', hne', h', hh', hc'⟩ := hf' V hV w713276
  refine ⟨V', w527709.trans w430636, hV', hne', Fin.append h h', fun k => ?_, ?_⟩
  · induction k using Fin.addCases with
    | left k => simpa using (hh k).mono A ψ w527709
    | right k => simpa using hh' k
  · refine ((hc.mono w527709).add hne' hc').congr fun z _ => ?_
    simp [Fin.sum_univ_add]

theorem w917340.mul (hx : w917340 M A i τ ψ x) (hx' : w917340 M A i τ ψ x') :
    w917340 M A i τ ψ (x * x') := by
  obtain ⟨n, a, f, hf⟩ := hx
  obtain ⟨m, a', f', hf'⟩ := hx'
  let e : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
  refine ⟨n * m, fun q => a (e.symm q).1 * a' (e.symm q).2,
    fun q => f (e.symm q).1 * f' (e.symm q).2, fun V₀ w846249 w776291 => ?_⟩
  obtain ⟨V, w430636, hV, w713276, h, hh, hc⟩ := hf V₀ w846249 w776291
  obtain ⟨V', w527709, hV', hne', h', hh', hc'⟩ := hf' V hV w713276
  refine ⟨V', w527709.trans w430636, hV', hne', fun q z => h (e.symm q).1 z * h' (e.symm q).2 z,
    fun q => ((hh _).mono A ψ w527709).mul A ψ (hh' _), ?_⟩
  refine ((hc.mono w527709).mul hc').congr fun z _ => ?_
  show (∑ k, i (a k) * h k z) * (∑ l, i (a' l) * h' l z) =
    ∑ q, i (a (e.symm q).1 * a' (e.symm q).2) * (h (e.symm q).1 z * h' (e.symm q).2 z)
  rw [show (∑ q, i (a (e.symm q).1 * a' (e.symm q).2) * (h (e.symm q).1 z * h' (e.symm q).2 z)) =
      ∑ p : Fin n × Fin m, i (a p.1 * a' p.2) * (h p.1 z * h' p.2 z) from
    e.symm.sum_comp (fun p : Fin n × Fin m => i (a p.1 * a' p.2) * (h p.1 z * h' p.2 z)),
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring

theorem w602196 {r : w935068 A.dim M → w652148 M L i τ}
    (hr : ∀ c, w917340 M A i τ ψ (r c)) (P : MvPolynomial (w935068 A.dim M) L) :
    w917340 M A i τ ψ (aeval r P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using w540109 (M := M) (A := A) (i := i) (τ := τ) (ψ := ψ) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p c hp => simpa using hp.mul (hr c)

omit [(w798904 L i τ M).IsPrime] in
theorem w177505 (w706694 : w581263) (hτ : w137641 τ)
    {Q : MvPolynomial (w935068 A.dim M) L} (hQ : Q ∉ w798904 L i τ M)
    {V₀ : Set (Fin A.dim → ℂ)} (w846249 : IsOpen V₀) (w776291 : V₀.Nonempty) :
    ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ ∀ z ∈ V, w058056 i τ M Q z ≠ 0 := by
  have hcont : Continuous (w058056 i τ M Q) :=
    (w108478 (fun c z => w304546 M τ z c)
      (fun c => w429382.w093723 hτ.2 c) (map i Q)).continuous
  refine ⟨V₀ ∩ {z | w058056 i τ M Q z ≠ 0}, Set.inter_subset_left,
    w846249.inter (isOpen_ne_fun hcont continuous_const), ?_, fun z hz => hz.2⟩
  by_contra hcon
  apply hQ
  refine w838886 w706694 i hτ Q w846249 w776291 fun z hz => ?_
  by_contra hz'
  exact hcon ⟨z, hz, hz'⟩

theorem w428102 (w706694 : w581263) (hτ : w137641 τ) (hM : 0 < M)
    (w532567 : X (w450659 hM) ∉ w798904 L i τ M) {c : w935068 A.dim M}
    (w887369 : ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.v777681),
      ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty →
        ∃ (h : Fin n → (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧
          V.Nonempty ∧ (∀ k, A.w754741 ψ (f k) (h k) V) ∧
          ∀ z ∈ V, w518980 hM τ c z = ∑ k, i (a k) * h k z) :
    w917340 M A i τ ψ
      (w545997 M L i τ (X c) / w545997 M L i τ (X (w450659 hM))) := by
  obtain ⟨n, a, f, w887369⟩ := w887369
  refine ⟨n, a, f, fun V₀ w846249 w776291 => ?_⟩
  obtain ⟨W, w938428, hW, w649785, w547309⟩ := w177505 (A := A) w706694 hτ w532567 w846249 w776291
  obtain ⟨h, V, hVW, hV, w713276, hf, hrel⟩ := w887369 W hW w649785
  refine ⟨V, hVW.trans w938428, hV, w713276, h, hf, X c, X (w450659 hM), rfl,
    fun z hz => ⟨w547309 z (hVW hz), ?_⟩⟩
  show ∑ k, i (a k) * h k z = _
  rw [← hrel z hz]
  simp [w518980]

variable (M A i τ ψ) in
def w852212 {m : ℕ} (x : Fin m → w652148 M L i τ) : Prop :=
  ∃ (n : ℕ) (a : Fin m → Fin n → L) (f : Fin n → A.v777681),
    ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
      ∃ h : Fin n → (Fin A.dim → ℂ) → ℂ, (∀ k, A.w754741 ψ (f k) (h k) V) ∧
        ∀ j, w988929 M i τ (x j) (fun z => ∑ k, i (a j k) * h k z) V

theorem w430378 : ∀ (m : ℕ) (x : Fin m → w652148 M L i τ),
    (∀ j, w917340 M A i τ ψ (x j)) → w852212 M A i τ ψ x := by
  intro m
  induction m with
  | zero =>
    intro x _
    exact ⟨0, fun j => j.elim0, Fin.elim0, fun V₀ w846249 w776291 =>
      ⟨V₀, subset_rfl, w846249, w776291, Fin.elim0, fun k => k.elim0, fun j => j.elim0⟩⟩
  | succ m ih =>
    intro x hx
    obtain ⟨n, a, f, hf⟩ := ih (fun j => x j.castSucc) (fun j => hx _)
    obtain ⟨n', a', f', hf'⟩ := hx (Fin.last m)
    refine ⟨n + n', Fin.lastCases (Fin.append 0 a') (fun j => Fin.append (a j) 0),
      Fin.append f f', fun V₀ w846249 w776291 => ?_⟩
    obtain ⟨V, w430636, hV, w713276, h, hh, hc⟩ := hf V₀ w846249 w776291
    obtain ⟨V', w527709, hV', hne', h', hh', hc'⟩ := hf' V hV w713276
    refine ⟨V', w527709.trans w430636, hV', hne', Fin.append h h', fun k => ?_, fun j => ?_⟩
    · induction k using Fin.addCases with
      | left k => simpa using (hh k).mono A ψ w527709
      | right k => simpa using hh' k
    · induction j using Fin.lastCases with
      | last => exact hc'.congr fun z _ => by simp [Fin.sum_univ_add]
      | cast j => exact ((hc j).mono w527709).congr fun z _ => by simp [Fin.sum_univ_add]

end Matching

theorem w482991 {ι R F : Type} [Field R] [Field F] [Algebra R F]
    (ρ : MvPolynomial ι R →ₐ[R] F) {c₀ : ι} (h₀ : ρ (X c₀) ≠ 0) {P : MvPolynomial ι R} {e : ℕ}
    (hP : P.IsHomogeneous e) : ρ P / ρ (X c₀) ^ e = aeval (fun c => ρ (X c) / ρ (X c₀)) P := by
  have hρ : ρ P = aeval (fun c => ρ (X c)) P := by
    conv_lhs => rw [MvPolynomial.aeval_unique ρ]
    rfl
  rw [hρ, aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ k ∈ d.support, d k = e := by
    have := hP (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [mul_div_assoc]
  congr 1
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, w795580]

theorem w785154 {ι L : Type} [Field L] (i : L →+* ℂ) (P Q : MvPolynomial ι ℂ) {e : ℕ}
    (hP : P.IsHomogeneous e) (hQ : Q.IsHomogeneous e) :
    ∃ (m : ℕ) (w : Fin m → ℂ) (w071842 w575483 : Fin m → MvPolynomial ι L),
      (letI := i.toAlgebra; LinearIndependent L w) ∧ (∀ j, (w071842 j).IsHomogeneous e) ∧
      (∀ j, (w575483 j).IsHomogeneous e) ∧ (∀ x : ι → ℂ, eval x P = ∑ j, w j * eval x (map i (w071842 j))) ∧
      ∀ x : ι → ℂ, eval x Q = ∑ j, w j * eval x (map i (w575483 j)) := by
  letI := i.toAlgebra
  classical
  let S : Finset ℂ := P.support.image (fun s => P.coeff s) ∪
    Q.support.image (fun s => Q.coeff s)
  let W := Submodule.span L (S : Set ℂ)
  let w202979 := Module.finBasis L W
  let cf : ℂ → Fin (Module.finrank L W) → L := fun γ j => if hγ : γ ∈ W then w202979.repr ⟨γ, hγ⟩ j else 0
  have hcf : ∀ γ ∈ W, γ = ∑ j, i (cf γ j) * (w202979 j : ℂ) := by
    intro γ hγ
    have := congrArg Subtype.val (w202979.sum_repr ⟨γ, hγ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def,
      RingHom.algebraMap_toAlgebra] at this
    simp only [cf, dif_pos hγ]
    exact this.symm
  let mk : MvPolynomial ι ℂ → Fin (Module.finrank L W) → MvPolynomial ι L :=
    fun R j => ∑ s ∈ R.support, monomial s (cf (R.coeff s) j)
  have w062960 : ∀ R : MvPolynomial ι ℂ, R.IsHomogeneous e → ∀ j, (mk R j).IsHomogeneous e := by
    intro R hR j
    refine IsHomogeneous.sum _ _ _ fun s hs => ?_
    refine isHomogeneous_monomial _ ?_
    have := hR (mem_support_iff.1 hs)
    have h2 : ∑ k ∈ s.support, s k = e := by simpa [Finsupp.weight_apply, Finsupp.sum] using this
    exact h2
  have w000881 : ∀ R : MvPolynomial ι ℂ, (∀ s ∈ R.support, R.coeff s ∈ W) →
      ∀ x : ι → ℂ, eval x R = ∑ j, (w202979 j : ℂ) * eval x (map i (mk R j)) := by
    intro R hR x
    simp only [mk, map_sum, map_monomial, eval_monomial, Finset.mul_sum]
    rw [Finset.sum_comm, eval_eq]
    refine Finset.sum_congr rfl fun s hs => ?_
    nth_rewrite 1 [hcf _ (hR s hs)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finsupp.prod]
    ring
  refine ⟨_, fun j => w202979 j, mk P, mk Q,
    w202979.linearIndependent.map' W.subtype (Submodule.ker_subtype W), w062960 P hP, w062960 Q hQ,
    w000881 P fun s hs => Submodule.subset_span ?_, w000881 Q fun s hs => Submodule.subset_span ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)

theorem w451844 {K L : Type} [Field K] [Field L] [Algebra K L] {d : ℕ}
    (w128421 : Module.Basis (Fin d) K L) (σ : K →+* ℂ) (i : L →+* ℂ)
    (w249225 : i.comp (algebraMap K L) = σ) {n : ℕ} (a : Fin n → L) (H : Fin n → ℂ) :
    ∑ l, i (w128421 l) * ∑ k, σ (w128421.repr (a k) l) * H k = ∑ k, i (a k) * H k := by
  have hig : ∀ k, i (a k) = ∑ l, σ (w128421.repr (a k) l) * i (w128421 l) := by
    intro k
    conv_lhs => rw [← w128421.sum_repr (a k)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_mul, ← w249225]
    rfl
  simp only [hig, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem w102766 {R N ι : Type} [Ring R] [AddCommGroup N]
    {_m : Module R N} [Fintype ι] {v : ι → N}
    (h : ∀ g : ι → R, ∑ k, g k • v k = 0 → ∀ k, g k = 0) : LinearIndependent R v :=
  (Fintype.linearIndependent_iff (R := R) (v := v)).2 h


end w439130.w611278
