import P.M76233
import P.M95777

noncomputable section

namespace w403962.w957938
open w357961 w357961.w560388.w846893 MvPolynomial
open w759676 (w330045 w025335)

section weights
variable {p : ℕ} [Fact p.Prime]

private theorem w948664 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, mul_left_comm]

theorem w463160 {ι : Type} {n : ℕ} (hn : 0 < n) {a : v174850 fun _ : ι => n}
    {c : ℕ} (h : v957260 p 1 a ≤ c) : Finsupp.weight (w724118 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  exact_mod_cast (w017895 hn a c).1 h

theorem w601685 {ι : Type} {n : ℕ} (hn : 0 < n) {a : v174850 fun _ : ι => n}
    {c : ℕ} (h : Finsupp.weight (w724118 p) a ≤ c * (p : ℤ) ^ (n - 1)) : v957260 p 1 a ≤ c :=
  (w017895 hn a c).2 (by exact_mod_cast h)

end weights

section affine
variable {p : ℕ} {K : Type} [Field K] {s n : ℕ}

variable (K s n) in
private abbrev w548619 : Type := v129527 (w330045 K n (Fin s)) fun _ : Option (Fin s) => n

variable (p K s n) in
private abbrev w654854 : w548559.w560912 (w548619 K s n) :=
  w548559.w178168 _ fun v => -w724118 p v

variable (p s n) in
private def w619596 (v : v973332 fun _ : Option (Fin s) => n) : ℤ :=
  if v.1.1 = none then 0 else w724118 p v

variable (p K s n) in
private abbrev w802493 : w548559.w560912 (w548619 K s n) :=
  w739323 (w548559.w178168 K (w724118 p)) (-Finsupp.weight (w619596 p s n))

variable (K s) in
def w295700 : MvPolynomial (Option (Fin s)) K →ₐ[K] MvPolynomial (Fin s) K :=
  aeval fun o => o.elim 1 X

private theorem w009747 {f : w548619 K s n} {x : ℤ}
    (hf : f ∈ (w654854 p K s n).F x) {a : v174850 fun _ : Option (Fin s) => n}
    (ha : a ∈ f.support) : -x ≤ Finsupp.weight (w724118 p) a := by
  have h := w548559.w731466.1 hf a ha
  have := w948664 (-1) (w724118 p) a
  simp only [neg_one_mul] at this
  rw [this] at h
  linarith

private theorem w553119 (c : K) :
    algebraMap K (w548619 K s n) c ∈ (w654854 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply]
  exact w548559.w789809 _ _

private theorem w248469 (c : K) :
    algebraMap K (w548619 K s n) c ∈ (w802493 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  exact w890533 _ (w548559.w789809 _ _)

private theorem w749646 (a : v174850 fun _ : Option (Fin s) => n) :
    0 ≤ Finsupp.weight (w619596 p s n) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_nonneg fun v _ => ?_
  unfold w619596 w724118
  split_ifs <;> positivity

variable [Fact p.Prime]

variable (p K s n) in
def w226800 : w300491 p (Option (Fin s)) (w330045 K n (Fin s)) :=
    fun o => o.elim 1 (w317477 p _ K)

omit [Fact p.Prime] in
private theorem w320312 (f : w548619 K s n) :
    f ∈ (w654854 p K s n).F 0 := by
  refine w548559.w731466.2 fun a _ => ?_
  have := w948664 (-1) (w724118 p) a
  simp only [neg_one_mul] at this
  rw [this]
  linarith [w415493 (p := p) a]

omit [Fact p.Prime] in
private theorem w598091 (o : Option (Fin s)) (m : ℕ) :
    w548559.w265716 (w654854 p K s n) (-1) m (w317477 p _ (w330045 K n (Fin s)) o) :=
  w753978 _ o m fun v _ => by
    rw [neg_one_mul]
    exact w548559.w901833 _ v

omit [Fact p.Prime] in
private theorem w562572 (m : ℕ) :
    w548559.w265716 (w802493 p K s n) 0 m (w317477 p _ (w330045 K n (Fin s)) none) :=
  w753978 _ none m fun v w573381 => w300543 v (by simp [Finsupp.weight_single, w619596, w573381])

omit [Fact p.Prime] in
private theorem w577385 (l : Fin s) (m : ℕ) :
    w548559.w265716 (w802493 p K s n) 1 m (w317477 p _ (w330045 K n (Fin s)) (some l)) :=
  w753978 _ (some l) m fun v w573381 => w300543 v
    (by simp [Finsupp.weight_single, w619596, w573381, w724118])

private theorem w014963 (w : WittVector p (w330045 K n (Fin s))) (m : ℕ) :
    w548559.w265716 (w654854 p K s n) 0 m
      (WittVector.map (C : w330045 K n (Fin s) →+* w548619 K s n) w) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact w548559.w789809 _ _

private theorem w014232 (l : Fin s) (m : ℕ) :
    w548559.w265716 (w802493 p K s n) 1 m
      (WittVector.map (C : w330045 K n (Fin s) →+* w548619 K s n) (w317477 p _ K l)) := by
  intro j _
  rw [WittVector.map_coeff, one_mul]
  refine w890533 _ ?_
  by_cases hj : j < n
  · have hc : (w317477 p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [w317477, hj]
    rw [hc]
    exact w548559.w901833 (w724118 p) _
  · have hc : (w317477 p (fun _ : Fin s => n) K l).coeff j = 0 := by simp [w317477, hj]
    rw [hc]
    exact zero_mem _

theorem w589488 (hn : 0 < n) {A : w330045 K n (Option (Fin s))} {c : ℕ}
    (hA : A ∈ w271546 p _ K 1 c) : ev K _ (w226800 p K s n) A ∈ w271546 p _ K 1 c := by
  refine w420796 hn ?_ le_rfl
  unfold ev
  refine w548559.w560912.w380315 _ (w548559.w957124 _) (fun a => ?_) (w724118 p) _ _ A (fun v _ => ?_)
    fun a ha => w463160 hn (w606670.1 hA a ha)
  · rw [MvPolynomial.algebraMap_eq]
    exact w548559.w789809 _ _
  · rcases v with ⟨⟨o, j⟩, hj⟩
    cases o with
    | none =>
      change (1 : WittVector p (w330045 K n (Fin s))).coeff j ∈ _
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [WittVector.one_coeff_zero]
        exact w548559.w957124 _ (by simp [w724118]) (w548559.w178168 K (w724118 p)).one
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    | some l =>
      change (w317477 p (fun _ : Fin s => n) K l).coeff j ∈ _
      have hc : (w317477 p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [w317477, hj]
      rw [hc]
      exact w548559.w901833 (w724118 p) _

theorem w780180 (hn : 0 < n) (f : MvPolynomial (Option (Fin s)) K) :
    ev K _ (w226800 p K s n) (w199037 p (fun _ : Option (Fin s) => n) K f) =
      w199037 p (fun _ : Fin s => n) K (w295700 K s f) := by
  have h : (ev K _ (w226800 p K s n)).comp (w199037 p (fun _ : Option (Fin s) => n) K) =
      (w199037 p (fun _ : Fin s => n) K).comp (w295700 K s) := by
    refine algHom_ext fun o => ?_
    have w573381 : (w317477 p (fun _ : Option (Fin s) => n) K o).coeff 0 =
        X (w846084.v906890 (fun _ => hn) o) :=
      w846084.w995281 (p := p) (A := K) (w846084.v906890 (fun _ => hn) o)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, w199037, aeval_X, map_pow, w573381, w695311]
    cases o <;> simp [w846084.v906890, w226800, w295700, w199037]
  exact DFunLike.congr_fun h f

private theorem w643037 (f : MvPolynomial (Option (Fin s)) K) :
    w295700 K s f =
      Polynomial.aeval (1 : MvPolynomial (Fin s) K) (optionEquivLeft K (Fin s) f) := by
  have h : w295700 K s =
      ((Polynomial.aeval (R := MvPolynomial (Fin s) K) (1 : MvPolynomial (Fin s) K)).restrictScalars
        K).comp (optionEquivLeft K (Fin s)).toAlgHom := by
    refine algHom_ext fun o => ?_
    cases o <;> simp [w295700, optionEquivLeft_apply]
  rw [h, AlgHom.comp_apply]
  rfl

private theorem w344811 (f : MvPolynomial (Option (Fin s)) K) (m : Fin s →₀ ℕ) :
    (w295700 K s f).coeff m =
      ∑ i ∈ (optionEquivLeft K (Fin s) f).support, f.coeff (m.optionElim i) := by
  rw [w643037, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [optionEquivLeft_coeff_coeff]

private theorem w585934 (d : Fin s →₀ ℕ) (i : ℕ) :
    Finsupp.weight 1 (d.optionElim i) = i + Finsupp.weight 1 d := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
    Fintype.sum_option, Finsupp.optionElim_apply_none]
  simp only [Finsupp.optionElim_apply_some]

theorem w419686 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) (h0 : f ≠ 0) : w295700 K s f ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero h0
  have hae : a.some.optionElim (a none) = a := Finsupp.optionElim_some a
  intro hz
  have hc : (w295700 K s f).coeff a.some = 0 := by simp [hz]
  rw [w344811, Finset.sum_eq_single (a none)] at hc
  · rw [hae] at hc
    exact ha hc
  · intro i _ hi
    by_contra w713276
    have h1 := hf w713276
    have h2 := hf ha
    rw [← hae, w585934] at h2
    rw [w585934] at h1
    omega
  · intro hnot
    have h3 : ((optionEquivLeft K (Fin s) f).coeff (a none)).coeff a.some =
        f.coeff (a.some.optionElim (a none)) := by simp [optionEquivLeft_coeff_coeff]
    rw [← h3, Polynomial.notMem_support_iff.1 hnot]
    simp

theorem w298575 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) : (w295700 K s f).totalDegree ≤ δ := by
  classical
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (w344811 f m ▸ mem_support_iff.1 hm)
  have h1 := hf hi
  rw [w585934] at h1
  have h2 : (m.sum fun _ e => e) = Finsupp.weight 1 m := by simp [Finsupp.weight_apply]
  omega

theorem w420143 {k : ℕ} {Q : w330045 K n (Fin s)}
    {Qs : w330045 K n (Option (Fin s))}
    (w005232 : ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : w300491 p (Fin s) S),
      ev K _ (fun o : Option (Fin s) => o.elim 1 y * x) Qs =
        (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y Q)
    (I : v174850 fun _ : Option (Fin s) => n) :
    ∃ (t : Finset (v174850 fun _ : Fin s => n))
      (c : (v174850 fun _ : Fin s => n) → w330045 K n (Fin s)),
      ev K _ (w226800 p K s n) (D p K I Qs) = ∑ J ∈ t, c J * D p K J Q ∧
      ∀ J, c J ≠ 0 → Finsupp.weight (w724118 p) J ≤ Finsupp.weight (w724118 p) I ∧
        c J ∈ (w548559.w178168 K (w724118 p)).F (Finsupp.weight (w724118 p) J) := by
  classical
  obtain ⟨M, hI⟩ : ∃ M : ℕ, Finsupp.weight (w724118 p) I < M + 1 :=
    ⟨(Finsupp.weight (w724118 p) I).toNat, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : w300491 p (Option (Fin s)) (w548619 K s n), e = w317477 p _ _ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : w300491 p (Fin s) (w548619 K s n), z = w300491.map C (w317477 p _ K) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : WittVector p (w548619 K s n),
      u = ∑ i ∈ Finset.range (M + 1), (-e none) ^ i := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : WittVector p (w548619 K s n), x = 1 + e none := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : w300491 p (Fin s) (w548619 K s n),
      y = fun j => (z j + e (some j)) * u := ⟨_, rfl⟩
  obtain ⟨pt, w167635⟩ : ∃ pt : w300491 p (Option (Fin s)) (w548619 K s n),
      pt = fun o => o.elim 1 y * x := ⟨_, rfl⟩
  have m1 : Monotone (w654854 p K s n).F := w548559.w957124 _
  have he1 (o) : w548559.w265716 (w654854 p K s n) (-1) (n - 1) (e o) := he ▸ w598091 o _
  have w333658 (j) : w548559.w265716 (w654854 p K s n) 0 (n - 1) (z j) := hz ▸ w014963 _ _
  have w938469 : w548559.w265716 (w802493 p K s n) 0 (n - 1) (e none) := he ▸ w562572 _
  have w039821 (j) : w548559.w265716 (w802493 p K s n) 1 (n - 1) (e (some j)) :=
    he ▸ w577385 j _
  have hzJ (j) : w548559.w265716 (w802493 p K s n) 1 (n - 1) (z j) := hz ▸ w014232 j _
  have hu1 : w548559.w265716 (w654854 p K s n) (-1) (n - 1) (u - 1) := by
    rw [hu, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    refine w548559.w265716.v078602 fun i _ => w548559.w265716.mono m1 ((he1 none).v480196.pow (i + 1)) ?_
    have : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    push_cast
    linarith
  have hu0 : w548559.w265716 (w654854 p K s n) 0 (n - 1) u := by
    have h := (w548559.w265716.v122109 (Φ := w654854 p K s n) (m := n - 1)).add
      (hu1.mono m1 (by norm_num))
    rwa [add_sub_cancel] at h
  have w556180 : w548559.w265716 (w802493 p K s n) 0 (n - 1) u := by
    rw [hu]
    exact w548559.w265716.v078602 fun i _ => (w938469.v480196.pow i).v712382 (mul_zero _)
  have hxJ : w548559.w265716 (w802493 p K s n) 0 (n - 1) x := by
    rw [hx]
    exact (w548559.w265716.v122109 (Φ := w802493 p K s n) (m := n - 1)).add w938469
  have w387727 (j) : w548559.w265716 (w654854 p K s n) (-1) (n - 1) ((y - z) j) := by
    have h : (y - z) j = z j * (u - 1) + e (some j) * u := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact (((w333658 j).mul hu1).v712382 (by norm_num)).add
      (((he1 (some j)).mul hu0).v712382 (by norm_num))
  have w954744 (j) : w548559.w265716 (w802493 p K s n) 1 (n - 1) ((y - z) j) := by
    have h : (y - z) j = (z j + e (some j)) * u + -z j := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact ((((hzJ j).add (w039821 j)).mul w556180).v712382 (add_zero _)).add (hzJ j).v480196
  have w969259 : u * x = 1 - (-e none) ^ (M + 1) := by
    rw [hu, hx, ← sub_neg_eq_add 1 (e none)]
    exact geom_sum_mul_neg (-e none) (M + 1)
  obtain ⟨d, hd⟩ : ∃ d : w300491 p (Option (Fin s)) (w548619 K s n),
      d = w300491.map C (w226800 p K s n) + e - pt := ⟨_, rfl⟩
  have w084702 (o) : w548559.w265716 (w654854 p K s n) (-((M + 1 : ℕ) : ℤ)) (n - 1) (d o) := by
    cases o with
    | none =>
      have h0 : d none = 0 := by
        simp only [hd, w167635, hx, Pi.sub_apply, Pi.add_apply, Option.elim_none, one_mul, w300491.map,
          w226800, map_one]
        ring
      rw [h0]
      exact w548559.w265716.v665726
    | some j =>
      have w004750 : w300491.map C (w226800 p K s n) (some j) = z j := by rw [hz]; rfl
      have h0 : d (some j) = (z j + e (some j)) * (-e none) ^ (M + 1) := by
        simp only [hd, w167635, Pi.sub_apply, Pi.add_apply, Option.elim_some, w004750, hy]
        linear_combination (-(z j + e (some j))) * w969259
      rw [h0]
      exact (((w333658 j).add ((he1 (some j)).mono m1 (by norm_num))).mul
        ((he1 none).v480196.pow (M + 1))).v712382 (by push_cast; ring)
  have h1 : ev K _ (w226800 p K s n) (D p K I Qs) = (ev K _ (pt + d) Qs).coeff I := by
    have hs : pt + d = w300491.map C (w226800 p K s n) + e := by rw [hd]; abel
    rw [hs, he, w772152]
  have h2 : (ev K _ (pt + d) Qs).coeff I = (ev K _ pt Qs).coeff I := by
    have w754179 : ev K _ d (monomial (0 : v174850 fun _ : Option (Fin s) => n) (1 : K)) = 1 := by
      simp [ev]
    rw [v393700 pt d Qs (Finset.subset_insert 0 _),
      ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _), w379477,
      Module.End.one_apply, w754179, mul_one]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_eq_left]
    have hmem : (∑ J ∈ (insert 0 (w073250 p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)) ∈
          (w654854 p K s n).F (-((M + 1 : ℕ) : ℤ)) := by
      refine sum_mem fun J w513829 => ?_
      have hm := w942560 _ m1 w553119 w084702 J
      have hle : -((M + 1 : ℕ) : ℤ) * Finsupp.weight (w724118 p) J ≤ -((M + 1 : ℕ) : ℤ) := by
        have := w092448 (p := p) (Finset.ne_of_mem_erase w513829)
        nlinarith
      simpa using (w654854 p K s n).mul
        (w320312 (ev K _ pt (D p K J Qs))) (m1 hle hm)
    by_contra w713276
    have := w009747 hmem (mem_support_iff.2 w713276)
    push_cast at this hI
    omega
  have h4 : ev K _ y Q =
      ∑ J ∈ (w073250 p _ K Q).support, C (D p K J Q) * ev K _ (y - z) (monomial J 1) := by
    conv_lhs => rw [← add_sub_cancel z y]
    rw [v393700 z (y - z) Q subset_rfl]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hz, w850502, w323136]
  refine ⟨(w073250 p _ K Q).support,
    fun J => ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ (y - z) (monomial J 1)).coeff I, ?_, ?_⟩
  · rw [h1, h2, w167635, w005232, h4, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, coeff_C_mul, mul_comm]
  · intro J hc
    have w422429 : (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) ∈ (w802493 p K s n).F 0 := by
      have h0 : x.coeff 0 ∈ (w802493 p K s n).F 0 := by simpa using hxJ 0 (Nat.zero_le _)
      simpa using w548559.w560912.pow _ (w548559.w560912.pow _ h0 (p ^ (n - 1))) (n * k)
    have w771924 := w942560 _ (w405972 (w548559.w957124 _) _)
      w248469 w954744 J
    have w653040 := w942560 _ m1 w553119 w387727 J
    have w036316 := (w802493 p K s n).mul w422429 w771924
    have w697741 := (w654854 p K s n).mul
      (w320312 ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k))) w653040
    refine ⟨by linarith [w009747 w697741 (mem_support_iff.2 hc)], ?_⟩
    refine w548559.w957124 _ ?_ (w024321.1 w036316 I)
    have := w749646 (p := p) I
    simp only [AddMonoidHom.neg_apply]
    linarith

end affine

theorem w129928 (w564485 : w025335) (s n k : ℕ) (hn : 0 < n) :
    ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : w330045 K n (Fin s)), Q ≠ 0 →
        Q ∈ w271546 p _ K 1 k →
        ∃ (m : ℕ) (J : Fin m → v174850 fun _ : Fin s => n) (A : Fin m → w330045 K n (Fin s))
          (h : MvPolynomial (Fin s) K), h ≠ 0 ∧ h.totalDegree ≤ e ∧
          w199037 p _ K h = ∑ i, A i * D p K (J i) Q ∧
          ∀ i, v957260 p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ w271546 p _ K 1 e := by
  obtain ⟨κ, hκ⟩ := w245915 ((s + 1) * (n - 1)) (n * k)
  refine ⟨κ + 2 * (s + 1) * n, fun p _ hp K _ _ _ Q w307765 w305288 => ?_⟩
  classical
  obtain ⟨Qs, w442760, w005232⟩ := w053501 w564485 p K (Fin s) n k Q hn w305288
  have w901466 : ev K _ (w226800 p K s n) Qs = Q := by
    have h := w005232 (w330045 K n (Fin s)) 1 (w317477 p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, w323136] at h
    exact h
  have w601673 : Qs ≠ 0 := fun h => w307765 (by rw [← w901466, h, map_zero])
  obtain ⟨h, δ, w767044, hhom, w407098, w468990⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K
    (Option (Fin s)) (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) w601673 w442760 le_rfl
  have w477261 := w202732 w442760 (w952297 (fun _ => hn) hhom) w468990
  set G : Set (w330045 K n (Fin s)) := {x | ∃ J : v174850 fun _ : Fin s => n,
      v957260 p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ w271546 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q}
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.sub_le n 1)
  have key (I : v174850 fun _ : Option (Fin s) => n)
      (hI : v957260 p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ)) (A)
      (hA : A ∈ w271546 p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ)) :
      ev K _ (w226800 p K s n) (D p K I Qs * A) ∈ Submodule.span K G := by
    have hw := w463160 (p := p) (c := 2 * ((s + 1) * (n - 1))) hn (by exact_mod_cast hI)
    obtain ⟨t, c, w354342, hc⟩ := w420143 (k := k) w005232 I
    rw [map_mul, w354342, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases w277847 : c J = 0
    · simp [w277847]
    obtain ⟨hJI, hcF⟩ := hc J w277847
    have hA' : A ∈ w271546 p _ K 1 (κ : ℝ) :=
      w606670.2 fun a ha => (w606670.1 hA a ha).trans (by exact_mod_cast w407098)
    have h2 := w294710 (w420796 hn hcF (hJI.trans hw)) (w589488 hn hA')
    refine Submodule.subset_span ⟨J, (w601685 hn (hJI.trans hw)).trans
      (by exact_mod_cast hc0), c J * ev K _ (w226800 p K s n) A,
      w606670.2 fun a ha => (w606670.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : w199037 p (fun _ : Fin s => n) K (w295700 K s h) ∈ Submodule.span K G := by
    rw [← w780180 hn]
    refine (Submodule.span_le
      (p := (Submodule.span K G).comap (ev K _ (w226800 p K s n)).toLinearMap)).2 ?_ w477261
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  choose J w513829 A hA hgA using fun i => (g i).2
  refine ⟨m, J, fun i => f i • A i, w295700 K s h, w419686 hhom w767044,
    (w298575 hhom).trans (w407098.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨w513829 i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  exact Finset.sum_congr rfl fun i _ => by rw [hgA i, smul_mul_assoc]

end w403962.w957938
