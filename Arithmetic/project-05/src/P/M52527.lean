module
public import P.M41266

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open w439130.w966260.Core w439130.w966260.v534810 MvPolynomial
namespace w642445

section Multivariate
variable {γ ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}

def v495401 (γ : Type) (a : ι → Fin (b + 1)) : γ ⊕ ι →₀ ℕ := ∑ i, Finsupp.single (.inr i) (a i : ℕ)

omit [DecidableEq ι] in
theorem w875885 (a : ι → Fin (b + 1)) (j : ι) : v495401 γ a (.inr j) = a j := by
  classical
  simp [v495401, Finsupp.single_apply]

omit [DecidableEq ι] in
theorem w488117 (a : ι → Fin (b + 1)) :
    (monomial (v495401 γ a) 1 : MvPolynomial (γ ⊕ ι) ℤ) = ∏ i, X (.inr i) ^ (a i : ℕ) := by
  rw [v495401, monomial_sum_one]
  exact Finset.prod_congr rfl fun i _ => X_pow_eq_monomial.symm

def w252984 (e : (ι → Fin (b + 1)) → γ) : MvPolynomial (γ ⊕ ι) ℤ :=
  ∑ a, X (.inl (e a)) * ∏ i, X (.inr i) ^ (a i : ℕ)

theorem w836557 {σ α : Type} [Fintype α] (m : α → σ →₀ ℕ) :
    w526300 (∑ a, monomial (m a) (1 : ℤ)) ≤ Fintype.card α := by
  classical
  calc w526300 (∑ a, monomial (m a) (1 : ℤ))
      = ∑ v ∈ (∑ a, monomial (m a) (1 : ℤ)).support, ∑ a, if m a = v then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [coeff_sum]
        simp [coeff_monomial]
    _ = ∑ a, ∑ v ∈ (∑ a, monomial (m a) (1 : ℤ)).support, if m a = v then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _a : α, 1 := Finset.sum_le_sum fun a _ => by
        rw [Finset.sum_ite_eq]
        split_ifs <;> omega
    _ = Fintype.card α := by simp

theorem w559940 {n : ℕ} (hn : Fintype.card ι ≤ n) (e : (ι → Fin (b + 1)) → γ) :
    v992012 (n * b + 1) (w252984 e) := by
  constructor
  · refine totalDegree_finsetSum_le fun a _ => (totalDegree_mul _ _).trans ?_
    have h : (∏ i, X (.inr i) ^ (a i : ℕ) : MvPolynomial (γ ⊕ ι) ℤ).totalDegree ≤ n * b := by
      refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun i _ => ?_).trans ?_)
      · rw [totalDegree_X_pow]
        exact Nat.lt_succ_iff.1 (a i).2
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right b hn
    rw [totalDegree_X]
    omega
  · have h : w252984 e = ∑ a, monomial (Finsupp.single (.inl (e a)) 1 + v495401 γ a) (1 : ℤ) :=
      Finset.sum_congr rfl fun a _ => by rw [monomial_single_add, pow_one, w488117]
    rw [h]
    refine (w836557 _).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    calc (b + 1) ^ Fintype.card ι ≤ (2 ^ b) ^ n :=
          (Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := b))) _).trans
            (Nat.pow_le_pow_right (Nat.two_pow_pos b) hn)
      _ ≤ 2 ^ (n * b + 1) := by
          rw [← pow_mul, mul_comm]
          exact Nat.pow_le_pow_right two_pos (Nat.le_succ _)

theorem w292767 (e : (ι → Fin (b + 1)) → γ) {c : γ → ℤ} {P : MvPolynomial (Empty ⊕ ι) ℤ}
    (hP : P.totalDegree ≤ b) (hc : ∀ a, c (e a) = P.coeff (v495401 Empty a)) :
    w809924 c (w252984 e) = P := by
  classical
  have inj : Function.Injective (v495401 Empty : (ι → Fin (b + 1)) → _) := fun a a' h =>
    funext fun j => Fin.ext (by rw [← w875885 (γ := Empty) a j, h, w875885])
  have sub : P.support ⊆ Finset.univ.image (v495401 Empty : (ι → Fin (b + 1)) → _) := fun v w573381 => by
    refine Finset.mem_image.2 ⟨fun j => ⟨v (.inr j), Nat.lt_succ_of_le
      (((monomial_le_degreeOf _ w573381).trans (degreeOf_le_totalDegree _ _)).trans hP)⟩, Finset.mem_univ _, ?_⟩
    ext (x | j)
    · exact x.elim
    · exact w875885 _ j
  calc w809924 c (w252984 e)
      = ∑ a : ι → Fin (b + 1), monomial (v495401 Empty a) (P.coeff (v495401 Empty a)) := by
        rw [w252984, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hc, ← mul_one (c (e a)), ← C_mul_monomial, w488117]
        simp [w809924]
    _ = ∑ v ∈ Finset.univ.image (v495401 Empty : (ι → Fin (b + 1)) → _), monomial v (P.coeff v) :=
        (Finset.sum_image (f := fun v => monomial v (P.coeff v)) inj.injOn).symm
    _ = ∑ v ∈ P.support, monomial v (P.coeff v) :=
        (Finset.sum_subset sub fun v _ w573381 => by rw [notMem_support_iff.1 w573381, map_zero]).symm
    _ = P := support_sum_monomial_coeff P

end Multivariate

theorem w775949 {σ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (h : v721114 X b P) (v : σ →₀ ℕ) :
    (P.coeff v).natAbs ≤ X ^ b := by
  by_cases w573381 : v ∈ P.support
  · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) w573381).trans h.2
  · rw [notMem_support_iff.1 w573381]
    exact Nat.zero_le _

section Univariate
variable {R S : Type} [CommRing R] [CommRing S]

def v139867 (g : ℕ → R) (n : ℕ) : Polynomial R := ∑ k ∈ Finset.range n, Polynomial.C (g k) * Polynomial.X ^ k

theorem w090516 (g : ℕ → R) (n k : ℕ) : (v139867 g n).coeff k = if k < n then g k else 0 := by
  simp only [v139867, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]

theorem w045101 (g : ℕ → R) (n : ℕ) : (Polynomial.X ^ n + v139867 g n).Monic :=
  Polynomial.monic_X_pow_add ((Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => by
    rw [w090516, if_neg (not_lt.2 hm)])

theorem w336450 (f : R →+* S) {g : ℕ → R} {g' : ℕ → S} {n : ℕ} (h : ∀ k < n, f (g k) = g' k) :
    (v139867 g n).map f = v139867 g' n := by
  ext k
  rw [Polynomial.coeff_map, w090516, w090516]
  split_ifs with hk
  · exact h k hk
  · exact map_zero f

variable {σ : Type} {g : ℕ → MvPolynomial σ ℤ} {n m : ℕ}

theorem w888351 (hg : ∀ k, v992012 m (g k)) (h : n ≤ m) : w596923 m (v139867 g (n + 1)) := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_, fun k => ?_⟩
  · rw [w090516, if_neg (by omega)]
  · rw [w090516]
    split_ifs
    · exact hg k
    · exact ⟨by simp, by simp⟩

theorem w302756 (hg : ∀ k, v992012 m (g k)) (h : n ≤ m) :
    w596923 m (Polynomial.X ^ n + v139867 g n) := by
  have e : Polynomial.X ^ n + v139867 g n = v139867 (fun k => if k < n then g k else 1) (n + 1) := by
    ext1 k
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, w090516, w090516]
    split_ifs <;> first | omega | simp
  rw [e]
  refine w888351 (fun k => ?_) h
  change v992012 m (if k < n then g k else 1)
  split_ifs
  · exact hg k
  · have one : w526300 (∑ _a : Unit, monomial (0 : σ →₀ ℕ) (1 : ℤ)) ≤ Fintype.card Unit :=
      w836557 fun _ => 0
    rw [Fintype.sum_unique, Fintype.card_unit, ← C_apply, C_1] at one
    exact ⟨by simp, one.trans Nat.one_le_two_pow⟩

end Univariate

structure v088177 (Φ B : Type) (s b : ℕ) where
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  pos : B → Fin s
  u : B → Φ
  u' : B → Φ
  w353116 : B → Φ
  rk : B → Fin (s + 1)
  w121532 : Fin (b + 1)
  w910392 : Φ → Fin (b + 1)
  w947049 : (rk root : ℕ) = 0
  step : ∀ β ≠ root, (rk (par β) : ℕ) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i

variable {Φ B : Type} {s b : ℕ}

theorem w040749 [Finite Φ] [Finite B] : Finite (v088177 Φ B s b) := by
  refine Finite.of_injective
    (fun σ => (σ.inv, σ.fr, σ.root, σ.par, σ.pos, σ.u, σ.u', σ.w353116, σ.rk, σ.w121532, σ.w910392)) ?_
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  rfl

def w721198 (B : Type) (s b : ℕ) (j : Bool ⊕ Φ × Bool) (k : ℕ) : MvPolynomial (v115311 Φ B s b ⊕ Fin s) ℤ :=
  w252984 fun a => .inl (j, ⟨k % (b + 1), Nat.mod_lt k b.succ_pos⟩, a)

def v088177.v452872 (σ : v088177 Φ B s b) : v827334 (v115311 Φ B s b) s Φ B where
  dl := w721198 B s b (.inl false) 0
  W := Polynomial.X ^ (σ.w121532 : ℕ) + v139867 (w721198 B s b (.inl true)) σ.w121532
  el f := v139867 (w721198 B s b (.inr (f, false))) (b + 1)
  mp f := Polynomial.X ^ (σ.w910392 f : ℕ) + v139867 (w721198 B s b (.inr (f, true))) (σ.w910392 f)
  inv := σ.inv
  fr := σ.fr
  root := σ.root
  par := σ.par
  rk β := σ.rk β
  pos := σ.pos
  P β := w252984 fun a => .inr (β, a)
  u := σ.u
  u' := σ.u'
  w353116 := σ.w353116
  monic := ⟨w045101 _ _, fun _ => w045101 _ _⟩
  w768924 β := Nat.lt_succ_iff.1 (σ.rk β).2
  w947049 := σ.w947049
  step := σ.step

theorem v088177.w447283 (σ : v088177 Φ B s b) : w674945 ((s + 1) * b + 1) σ.v452872 := by
  have coeff : ∀ j k, v992012 ((s + 1) * b + 1) (w721198 (Φ := Φ) B s b j k) := fun j k =>
    w559940 (by simp) _
  have hb : b ≤ (s + 1) * b + 1 := (Nat.le_mul_of_pos_left b s.succ_pos).trans (Nat.le_succ _)
  exact ⟨coeff _ _, w302756 (coeff _) ((Nat.lt_succ_iff.1 σ.w121532.2).trans hb),
    fun _ => w888351 (coeff _) hb,
    fun f => w302756 (coeff _) ((Nat.lt_succ_iff.1 (σ.w910392 f).2).trans hb),
    fun _ => w559940 (by simp) _⟩

def w439389 (𝓜 : v827334 Empty s Φ B) : Bool ⊕ Φ × Bool → Polynomial (MvPolynomial (Empty ⊕ Fin s) ℤ)
  | .inl false => Polynomial.C 𝓜.dl
  | .inl true => 𝓜.W
  | .inr (f, false) => 𝓜.el f
  | .inr (f, true) => 𝓜.mp f

def v929803 (b : ℕ) (𝓜 : v827334 Empty s Φ B) : v115311 Φ B s b → ℤ :=
  Sum.elim (fun q => ((w439389 𝓜 q.1).coeff q.2.1).coeff (v495401 Empty q.2.2))
    fun q => (𝓜.P q.1).coeff (v495401 Empty q.2)

variable {X : ℕ} {𝓜 : v827334 Empty s Φ B}

theorem w738789 (h : w158794 X b 𝓜) (j : Bool ⊕ Φ × Bool) (k : ℕ) : v721114 X b ((w439389 𝓜 j).coeff k) := by
  rcases j with (_ | _) | ⟨f, _ | _⟩
  · rw [w439389, Polynomial.coeff_C]
    split_ifs
    · exact h.1
    · exact ⟨by simp, by simp [w526300]⟩
  · exact h.2.1.2 k
  · exact (h.2.2.1 f).1.2 k
  · exact (h.2.2.1 f).2.2 k

theorem w448715 (h : w158794 X b 𝓜) (j : Bool ⊕ Φ × Bool) {k : ℕ} (hk : k < b + 1) :
    w809924 (v929803 b 𝓜) (w721198 B s b j k) = (w439389 𝓜 j).coeff k :=
  w292767 _ (w738789 h j k).1 fun a => by
    simp only [v929803, Sum.elim_inl, Nat.mod_eq_of_lt hk]

theorem w882808 (h : w158794 X b 𝓜) (j : Bool ⊕ Φ × Bool) (hm : (w439389 𝓜 j).Monic)
    (hd : (w439389 𝓜 j).natDegree ≤ b) :
    (Polynomial.X ^ (w439389 𝓜 j).natDegree + v139867 (w721198 B s b j) (w439389 𝓜 j).natDegree).map
      (w809924 (v929803 b 𝓜)) = w439389 𝓜 j := by
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    w336450 _ (g := w721198 B s b j) (g' := fun k => (w439389 𝓜 j).coeff k) (n := (w439389 𝓜 j).natDegree)
      fun k hk => w448715 h j (hk.trans (Nat.lt_succ_of_le hd))]
  exact hm.as_sum.symm

def w935105 (h : w158794 X b 𝓜) : v088177 Φ B s b where
  inv := 𝓜.inv
  fr := 𝓜.fr
  root := 𝓜.root
  par := 𝓜.par
  pos := 𝓜.pos
  u := 𝓜.u
  u' := 𝓜.u'
  w353116 := 𝓜.w353116
  rk β := ⟨𝓜.rk β, Nat.lt_succ_of_le (𝓜.w768924 β)⟩
  w121532 := ⟨𝓜.W.natDegree, Nat.lt_succ_of_le h.2.1.1⟩
  w910392 f := ⟨(𝓜.mp f).natDegree, Nat.lt_succ_of_le (h.2.2.1 f).2.1⟩
  w947049 := 𝓜.w947049
  step := 𝓜.step

theorem w717572 (h : w158794 X b 𝓜) : w440010 (w935105 h).v452872 (v929803 b 𝓜) 𝓜 where
  tree := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  poly := ⟨(w448715 h (.inl false) b.succ_pos).trans Polynomial.coeff_C_zero,
    w882808 h (.inl true) 𝓜.monic.1 h.2.1.1,
    fun f => ⟨(w336450 _ (g := w721198 B s b (.inr (f, false))) (g' := fun k => (𝓜.el f).coeff k)
        fun _ hk => w448715 h (.inr (f, false)) hk).trans
        (Polynomial.as_sum_range_C_mul_X_pow' (𝓜.el f) (Nat.lt_succ_of_le (h.2.2.1 f).1.1)).symm,
      w882808 h (.inr (f, true)) (𝓜.monic.2 f) (h.2.2.1 f).2.1⟩,
    fun β => w292767 _ (h.2.2.2 β).1 fun _ => rfl⟩

end w642445
open w642445

theorem w779090 : w995731 := by
  intro Φ B _ _ s b
  haveI := w040749 (Φ := Φ) (B := B) (s := s) (b := b)
  refine ⟨Set.range v088177.v452872, Set.finite_range _, ?_, fun X 𝓜 h =>
    ⟨_, ⟨w935105 h, rfl⟩, v929803 b 𝓜, w717572 h, ?_⟩⟩
  · rintro _ ⟨σ, rfl⟩
    exact σ.w447283
  · rintro (q | q)
    · exact w775949 (w738789 h q.1 q.2.1) _
    · exact w775949 (h.2.2.2 q.1) _

end w439130.w966260.w930355
