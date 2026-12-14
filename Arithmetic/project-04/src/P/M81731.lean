import P.M91589

namespace w439130.w705092.v746865

open w439130.V.w052580

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma w859825 {A : Subalgebra k K} (q : PrimeSpectrum A) {x : K} (hx : x ∈ A) :
    x ∈ w730142 A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simpa using hx⟩

private lemma w326718 {A : Subalgebra k K} (q : PrimeSpectrum A) {x y : K}
    (hx : x ∈ w730142 A q) (hy : y ∈ w730142 A q) : x + y ∈ w730142 A q := by
  obtain ⟨s, hs, hsx⟩ := hx
  obtain ⟨t, ht, w722735⟩ := hy
  refine ⟨s * t, fun h => (q.isPrime.mem_or_mem h).elim hs ht, ?_⟩
  have h : ((s * t : A) : K) * (x + y) = (t : K) * ((s : K) * x) + (s : K) * ((t : K) * y) := by
    push_cast
    ring
  rw [h]
  exact A.add_mem (A.mul_mem t.2 hsx) (A.mul_mem s.2 w722735)

private lemma w061685 {A : Subalgebra k K} (q : PrimeSpectrum A) {a x : K} (ha : a ∈ A)
    (hx : x ∈ w730142 A q) : a * x ∈ w730142 A q := by
  obtain ⟨s, hs, hsx⟩ := hx
  exact ⟨s, hs, by rw [mul_left_comm]; exact A.mul_mem ha hsx⟩

private lemma w008656 {A : Subalgebra k K} (q : PrimeSpectrum A) {s : A}
    (hs : s ∉ q.asIdeal) : (s : K) ≠ 0 := fun h =>
  hs (by rw [show s = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)

private lemma w963350 (hA : w390787) {A : Subalgebra k K}
    (q : PrimeSpectrum A) {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ w730142 A q) :
    ∃ s : A, s ∉ q.asIdeal ∧ ∀ i, f i ∈ v108557 A s := by
  classical
  choose b hb hbf using hf
  have w728137 : (∏ i, b i) ∉ q.asIdeal := fun h => by
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hb i hi
  refine ⟨∏ i, b i, w728137, fun i => ?_⟩
  refine ((hA k K A _ (∏ i, b i).2 (w008656 q w728137)).1 (f i)).2 ⟨1, ?_⟩
  rw [pow_one, ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i), Subalgebra.coe_mul,
    mul_comm ((b i : A) : K), mul_assoc]
  exact A.mul_mem (SetLike.coe_mem _) (hbf i)

private lemma w688668 {S : Subalgebra k K} {n : ℕ} (z : Fin n → K)
    {T : Set K} (hTS : Algebra.adjoin k T ≤ S)
    (hT : ∀ t ∈ T, ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
      KaehlerDifferential.D k K t = ∑ i, c i • KaehlerDifferential.D k K (z i))
    {x : K} (hx : x ∈ Algebra.adjoin k T) : ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
      KaehlerDifferential.D k K x = ∑ i, c i • KaehlerDifferential.D k K (z i) := by
  induction hx using Algebra.adjoin_induction with
  | mem t ht => exact hT t ht
  | algebraMap r => exact ⟨0, fun _ => S.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, w643909⟩ := hx
    obtain ⟨c', hc', w461311⟩ := hy
    exact ⟨c + c', fun i => S.add_mem (hc i) (hc' i), by
      simp [w643909, w461311, add_smul, Finset.sum_add_distrib]⟩
  | mul x y hxm w895458 hx hy =>
    obtain ⟨c, hc, w643909⟩ := hx
    obtain ⟨c', hc', w461311⟩ := hy
    refine ⟨fun i => x * c' i + y * c i,
      fun i => S.add_mem (S.mul_mem (hTS hxm) (hc' i)) (S.mul_mem (hTS w895458) (hc i)), ?_⟩
    rw [Derivation.leibniz, w643909, w461311, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_smul, mul_smul, mul_smul]

theorem w303923 : w262201 := by
  intro hA k K _ _ _ n d y A q z a hfg hL
  classical
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨G, hG⟩ := hfg
  have w748681 : ∀ x ∈ A, x ∈ w730142 A q := fun x hx => w859825 q hx
  have w091380 : ∀ g : G, (g : K) ∈ A := fun g => hG ▸ Algebra.subset_adjoin g.2
  choose c w916902 w643909 using fun g : G => hL.span g (w748681 _ (w091380 g))
  let m : Fin n → K := fun i => (∏ j ∈ Finset.univ.erase i, z j) / z i
  let J : Fin n → Ideal A := fun i =>
    { carrier := {x | (x : K) * m i ∈ w730142 A q}
      add_mem' := fun {x y} hx hy => by
        simpa only [Set.mem_ofPred_eq, Subalgebra.coe_add, add_mul] using w326718 q hx hy
      zero_mem' := by simpa using w748681 0 A.zero_mem
      smul_mem' := fun r x hx => by
        simpa only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, mul_assoc] using
          w061685 q r.2 hx }
  choose w083519 w480907 using fun i => IsNoetherian.noetherian (J i)
  have w490813 : ∀ i, ∀ g ∈ w083519 i, (g : K) / z i ∈ w730142 A q := fun i g hg => by
    have w564648 : g ∈ J i := w480907 i ▸ Ideal.subset_span hg
    exact hL.coprime i g (w748681 _ g.2) (by rw [mul_div_assoc]; exact w564648)
  obtain ⟨l, hl, w352298, w328243, hmono⟩ := hL.monomial
  let f : Fin n ⊕ (G × Fin n) ⊕ (Σ i, w083519 i) ⊕ Fin d ⊕ Bool → K :=
    Sum.elim z (Sum.elim (fun p => c p.1 p.2) (Sum.elim (fun p => (p.2 : K) / z p.1)
      (Sum.elim (fun j => y j / y l) fun b => cond b
        (w938749 (fun j => y j / y l) / ∏ i, z i ^ a i) ((∏ i, z i ^ a i) / w938749 fun j => y j / y l))))
  have hf : ∀ x, f x ∈ w730142 A q := by
    rintro (i | ⟨g, i⟩ | ⟨i, g⟩ | j | (_ | _))
    · exact (hL.mem i).1
    · exact w916902 g i
    · exact w490813 i g g.2
    · exact w352298 j
    · exact hmono
    · exact w328243
  obtain ⟨s, hsq, hs⟩ := w963350 hA q f hf
  have hs0 : (s : K) ≠ 0 := w008656 q hsq
  have w088162 := (hA k K A s s.2 hs0).1
  have w001722 : ∀ x ∈ A, x ∈ v108557 A s := fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  have hinv : (s : K)⁻¹ ∈ v108557 A s := Algebra.subset_adjoin (Set.mem_insert _ _)
  have w337704 : ∀ x ∈ A, ∃ e : Fin n → K, (∀ i, e i ∈ v108557 A s) ∧
      KaehlerDifferential.D k K x = ∑ i, e i • KaehlerDifferential.D k K (z i) := by
    intro x hx
    rw [← hG] at hx
    refine w688668 z (by rw [hG]; exact fun x hx => w001722 x hx)
      (fun t ht => ⟨c ⟨t, ht⟩, fun i => hs (.inr (.inl (⟨t, ht⟩, i))), w643909 ⟨t, ht⟩⟩) hx
  refine ⟨s, hsq, ⟨fun i => ⟨hs (.inl i), (hL.mem i).2⟩, fun w hw => ?_, fun i w hw w554065 => ?_,
    ⟨l, hl, fun j => hs (.inr (.inr (.inr (.inl j)))), hs (.inr (.inr (.inr (.inr true)))),
      hs (.inr (.inr (.inr (.inr false))))⟩⟩⟩
  · refine w688668 z le_rfl ?_ hw
    rintro t (rfl | ht)
    · obtain ⟨e, he, w378356⟩ := w337704 s s.2
      refine ⟨fun i => -((s : K)⁻¹ ^ 2) * e i,
        fun i => mul_mem (neg_mem (pow_mem hinv 2)) (he i), ?_⟩
      rw [Derivation.leibniz_inv, w378356, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm
    · exact w337704 t ht
  · obtain ⟨e, he⟩ := (w088162 w).1 hw
    obtain ⟨e', w681963⟩ := (w088162 _).1 w554065
    have w598513 : (s : K) ^ (e + e') * w ∈ A := by
      rw [pow_add, mul_comm ((s : K) ^ e), mul_assoc]
      exact A.mul_mem (A.pow_mem s.2 e') he
    let u : A := ⟨(s : K) ^ (e + e') * w, w598513⟩
    have hu : u ∈ J i := by
      show (s : K) ^ (e + e') * w * m i ∈ w730142 A q
      refine w748681 _ ?_
      have h : (s : K) ^ (e + e') * w * m i =
          (s : K) ^ e * ((s : K) ^ e' * (w * (∏ j ∈ Finset.univ.erase i, z j) / z i)) := by
        simp only [m]
        ring
      rw [h]
      exact A.mul_mem (A.pow_mem s.2 e) w681963
    rw [← w480907 i] at hu
    have key : ∀ x ∈ Ideal.span (w083519 i : Set A), (x : K) / z i ∈ v108557 A s := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact hs (.inr (.inr (.inl ⟨i, x, hx⟩)))
      | zero => simp
      | add x y _ _ hx hy => simpa only [Subalgebra.coe_add, add_div] using add_mem hx hy
      | smul r x _ hx =>
        simpa only [smul_eq_mul, Subalgebra.coe_mul, mul_div_assoc] using mul_mem (w001722 _ r.2) hx
    have hw' : w / z i = ((s : K)⁻¹) ^ (e + e') * ((u : K) / z i) := by
      show w / z i = ((s : K)⁻¹) ^ (e + e') * ((s : K) ^ (e + e') * w / z i)
      rw [mul_div_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs0, one_pow, one_mul]
    rw [hw']
    exact mul_mem (pow_mem hinv _) (key u hu)

end w439130.w705092.v746865
