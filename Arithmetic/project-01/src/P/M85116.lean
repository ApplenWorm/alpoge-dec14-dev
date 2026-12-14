import P.M93562

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194.v795747.w337283

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section LocalRing

variable {Y : v827334 k K} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.w667821 b)}

private theorem w302266 {s t : Y.w667821 b} (hs : s ∉ q.asIdeal) (ht : t ∉ q.asIdeal) :
    s * t ∉ q.asIdeal := fun h => (q.isPrime.mem_or_mem h).elim hs ht

private theorem w169579 {y w : K} (hy : y ∈ Y.w461946 b q) (hw : w ∈ Y.w461946 b q) :
    y * w ∈ Y.w461946 b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨t, ht, w895881⟩ := hw
  refine ⟨s * t, w302266 hs ht, ?_⟩
  have e : ((s * t : Y.w667821 b) : K) * (y * w) = ((s : K) * y) * ((t : K) * w) := by
    rw [MulMemClass.coe_mul]; ring
  rw [e]
  exact mul_mem hsy w895881

private theorem w072165 {y w : K} (hy : y ∈ Y.w461946 b q) (hw : w ∈ Y.w461946 b q) :
    y + w ∈ Y.w461946 b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨t, ht, w895881⟩ := hw
  refine ⟨s * t, w302266 hs ht, ?_⟩
  have e : ((s * t : Y.w667821 b) : K) * (y + w) =
      (t : K) * ((s : K) * y) + (s : K) * ((t : K) * w) := by
    rw [MulMemClass.coe_mul]; ring
  rw [e]
  exact add_mem (mul_mem t.2 hsy) (mul_mem s.2 w895881)

private theorem w595471 {y : K} (hy : y ∈ Y.w461946 b q) : -y ∈ Y.w461946 b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  exact ⟨s, hs, by rw [mul_neg]; exact neg_mem hsy⟩

variable (Y b q) in
private def w225563 : Subring K where
  carrier := Y.w461946 b q
  mul_mem' := w169579
  one_mem' := w175805 Y b q (one_mem _)
  add_mem' := w072165
  zero_mem' := w175805 Y b q (zero_mem _)
  neg_mem' := w595471

private theorem w218050 {y : K} : y ∈ w225563 Y b q ↔ y ∈ Y.w461946 b q := Iff.rfl

private theorem w036559 {y w : K} (hy : y ∈ Y.w461946 b q) (hw : w ∈ Y.w461946 b q) :
    y - w ∈ Y.w461946 b q := by
  rw [sub_eq_add_neg]; exact w072165 hy (w595471 hw)

private theorem w963601 {ι : Type} [Finite ι] (y : ι → K)
    (hy : ∀ i, y i ∈ Y.w461946 b q) :
    ∃ t : Y.w667821 b, t ∉ q.asIdeal ∧ ∀ i, (t : K) * y i ∈ Y.w667821 b := by
  classical
  have := Fintype.ofFinite ι
  choose s hs hsy using hy
  refine ⟨∏ i, s i, fun h => ?_, fun i => ?_⟩
  · exact (q.asIdeal.primeCompl.prod_mem fun i _ => hs i) h
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have e : (((∏ j ∈ Finset.univ.erase i, s j) * s i : Y.w667821 b) : K) * y i =
        ((∏ j ∈ Finset.univ.erase i, s j : Y.w667821 b) : K) * ((s i : K) * y i) := by
      rw [MulMemClass.coe_mul]; ring
    rw [e]
    exact mul_mem (Subtype.prop _) (hsy i)

private theorem w872033 (E : Derivation k K K) (hE : ∀ y ∈ Y.w667821 b, E y ∈ Y.w667821 b)
    {y : K} (hy : y ∈ Y.w461946 b q) : E y ∈ Y.w461946 b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  refine ⟨s * s, w302266 hs hs, ?_⟩
  have e : ((s * s : Y.w667821 b) : K) * E y =
      (s : K) * E ((s : K) * y) - E (s : K) * ((s : K) * y) := by
    rw [E.leibniz, smul_eq_mul, smul_eq_mul, MulMemClass.coe_mul]; ring
  rw [e]
  exact sub_mem (mul_mem s.2 (hE _ hsy)) (mul_mem (hE _ s.2) hsy)

private theorem w892613 (E : Derivation k K K)
    (hE : ∀ i, E (Y.x i / Y.x b) ∈ Y.w667821 b) : ∀ y ∈ Y.w667821 b, E y ∈ Y.w667821 b := by
  intro y hy
  have hy' : y ∈ Algebra.adjoin k (Set.range fun i => Y.x i / Y.x b) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hE i
  | algebraMap r => rw [E.map_algebraMap]; exact zero_mem _
  | add x w _ _ hx hw => rw [map_add]; exact add_mem hx hw
  | mul x w hx' hw' hx hw =>
    have hx'' : x ∈ Y.w667821 b := hx'
    have hw'' : w ∈ Y.w667821 b := hw'
    rw [E.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx'' hw) (mul_mem hw'' hx)

private theorem w975492 {J : Submodule (Y.w667821 b) K} {w : w849910 k K} :
    w ∈ w714957 Y b J ↔ (∀ y ∈ Y.w667821 b, w.1 y ∈ Y.w667821 b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.w667821 b := Iff.rfl

end LocalRing

private theorem w376412 {ι : Type} (E : Derivation k K K) {z : ι → K} (hz : ∀ i, z i ≠ 0)
    (a : ι → ℕ) (S : Finset ι) :
    E (∏ i ∈ S, z i ^ a i) = (∑ i ∈ S, (a i : K) * (E (z i) / z i)) * ∏ i ∈ S, z i ^ a i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, E.leibniz, ih, E.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    have w004750 := hz j
    rcases Nat.eq_zero_or_pos (a j) with h | h
    · simp only [h, Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, mul_zero, add_zero]
    · obtain ⟨r, hr⟩ : ∃ r, a j = r + 1 := ⟨a j - 1, by omega⟩
      simp only [hr, Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring

variable [CharZero k] {n s d : ℕ} {Y₀ Y : v827334 k K} {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}
  {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.w667821 b)} {z : Fin n → K}
  {a : Fin n → ℕ} {l : Fin s}

omit [CharZero k] in
private theorem w180697 (hz : ∀ i, z i ≠ 0) (D : Derivation k K K) (m : Fin n)
    (hD : ∀ i, D (z i) = if i = m then 1 else 0) :
    w112940 z a m * D (∏ i, z i ^ a i) = (a m : K) * ∏ i, z i ^ a i := by
  rw [w376412 D hz a, ← mul_assoc]
  congr 1
  simp only [hD, ite_div, one_div, zero_div, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  unfold w112940
  split_ifs with h
  · field_simp [hz m]
  · have h0 : a m = 0 := by omega
    simp [h0]

omit [CharZero k] in
private theorem w859298 (hloc : w182612 Y₀ Y g d b₀ b q z a l) (m : Fin n) :
    w112940 z a m ∈ Y.w461946 b q := by
  unfold w112940
  split_ifs
  · exact (hloc.1 m).1
  · exact w175805 Y b q (one_mem _)

omit [CharZero k] in
private theorem w259740 (hloc : w182612 Y₀ Y g d b₀ b q z a l) :
    w926546 Y₀ g d b₀ l ≠ 0 :=
  div_ne_zero hloc.2.2.1 (pow_ne_zero _ (Y₀.x_ne b₀))

omit [CharZero k] in
private theorem w329043 (hloc : w182612 Y₀ Y g d b₀ b q z a l) :
    ∏ i, z i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hloc.1 i).2.1

omit [CharZero k] in
private theorem w720664 (hloc : w182612 Y₀ Y g d b₀ b q z a l)
    (D : Derivation k K K) (m : Fin n) (hD : ∀ i, D (z i) = if i = m then 1 else 0)
    (w886360 : ∀ w ∈ Y.w461946 b q, D w ∈ Y.w461946 b q) (l' : Fin s) :
    w112940 z a m * D (w926546 Y₀ g d b₀ l') / w926546 Y₀ g d b₀ l ∈ Y.w461946 b q := by
  have w029106 := w259740 hloc
  have hπ := w329043 hloc
  have w372603 := w180697 (a := a) (fun i => (hloc.1 i).2.1) D m hD
  obtain ⟨u, hu, hfu⟩ : ∃ u ∈ Y.w461946 b q, w926546 Y₀ g d b₀ l' = u * ∏ i, z i ^ a i :=
    ⟨_, hloc.2.2.2.2 l', (div_mul_cancel₀ _ hπ).symm⟩
  obtain ⟨w, hw, w760032⟩ : ∃ w ∈ Y.w461946 b q, ∏ i, z i ^ a i = w * w926546 Y₀ g d b₀ l :=
    ⟨_, hloc.2.2.2.1, (div_mul_cancel₀ _ w029106).symm⟩
  have e : w112940 z a m * D (w926546 Y₀ g d b₀ l') / w926546 Y₀ g d b₀ l =
      ((a m : K) * u + w112940 z a m * D u) * w := by
    rw [hfu, D.leibniz, smul_eq_mul, smul_eq_mul]
    have e2 : w112940 z a m * (u * D (∏ i, z i ^ a i) + (∏ i, z i ^ a i) * D u) =
        u * (w112940 z a m * D (∏ i, z i ^ a i)) +
          (∏ i, z i ^ a i) * (w112940 z a m * D u) := by
      ring
    rw [e2, w372603, w760032]
    field_simp
  rw [e]
  refine w169579 (w072165 (w169579 ?_ hu) (w169579 (w859298 hloc m)
    (w886360 u hu))) hw
  exact w175805 Y b q (natCast_mem _ _)

omit [CharZero k] in
private theorem w155844 (hloc : w182612 Y₀ Y g d b₀ b q z a l) {h : K}
    (hh : h ∈ w685838 Y₀ Y g d b₀ b) : h / ∏ i, z i ^ a i ∈ Y.w461946 b q := by
  have hh' : h ∈ Submodule.span (Y.w667821 b) (Set.range (w926546 Y₀ g d b₀)) := hh
  clear hh
  induction hh' using Submodule.span_induction with
  | mem x hx => obtain ⟨l', rfl⟩ := hx; exact hloc.2.2.2.2 l'
  | zero => rw [zero_div]; exact w175805 Y b q (zero_mem _)
  | add x w _ _ hx hw => rw [add_div]; exact w072165 hx hw
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact w169579 (w175805 Y b q r.2) hx

omit [CharZero k] in
private theorem w298330 (E : Derivation k K K) (hE : ∀ y ∈ Y.w667821 b, E y ∈ Y.w667821 b)
    (hgen : ∀ l', E (w926546 Y₀ g d b₀ l') ∈ w685838 Y₀ Y g d b₀ b) :
    ∀ h ∈ w685838 Y₀ Y g d b₀ b, E h ∈ w685838 Y₀ Y g d b₀ b := by
  intro h hh
  have hh' : h ∈ Submodule.span (Y.w667821 b) (Set.range (w926546 Y₀ g d b₀)) := hh
  clear hh
  induction hh' using Submodule.span_induction with
  | mem x hx => obtain ⟨l', rfl⟩ := hx; exact hgen l'
  | zero => rw [map_zero]; exact zero_mem _
  | add x w _ _ hx hw => rw [map_add]; exact add_mem hx hw
  | smul r x hx' hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, E.leibniz, smul_eq_mul, smul_eq_mul, mul_comm x]
    have hx'' : x ∈ w685838 Y₀ Y g d b₀ b := hx'
    exact add_mem ((w685838 Y₀ Y g d b₀ b).smul_mem r hx)
      ((w685838 Y₀ Y g d b₀ b).smul_mem ⟨E r, hE r r.2⟩ hx'')

private theorem w206842 (hloc : w182612 Y₀ Y g d b₀ b q z a l) (E : Derivation k K K)
    (w131366 : ∀ y ∈ Y.w667821 b, E y ∈ Y.w667821 b)
    (w771924 : ∀ h ∈ w685838 Y₀ Y g d b₀ b, E h ∈ w685838 Y₀ Y g d b₀ b) (m : Fin n)
    (ham : 0 < a m) : E (z m) / z m ∈ Y.w461946 b q := by
  classical
  have hz : ∀ i, z i ≠ 0 := fun i => (hloc.1 i).2.1
  have w490566 : ∀ i, z i ∈ Y.w461946 b q := fun i => (hloc.1 i).1
  have w610154 : ∀ y ∈ Y.w461946 b q, E y ∈ Y.w461946 b q := fun y hy => w872033 E w131366 hy
  have w029106 := w259740 hloc
  have hπ := w329043 hloc
  obtain ⟨w, hw, w760032⟩ : ∃ w ∈ Y.w461946 b q, ∏ i, z i ^ a i = w * w926546 Y₀ g d b₀ l :=
    ⟨_, hloc.2.2.2.1, (div_mul_cancel₀ _ w029106).symm⟩
  have hfl : w926546 Y₀ g d b₀ l ∈ w685838 Y₀ Y g d b₀ b := Submodule.subset_span ⟨l, rfl⟩
  have h1 : E (∏ i, z i ^ a i) / ∏ i, z i ^ a i ∈ Y.w461946 b q := by
    have e : E (∏ i, z i ^ a i) = E w * w926546 Y₀ g d b₀ l + w * E (w926546 Y₀ g d b₀ l) := by
      rw [w760032, E.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have e2 : E (∏ i, z i ^ a i) / ∏ i, z i ^ a i = E w * (w926546 Y₀ g d b₀ l / ∏ i, z i ^ a i) +
        w * (E (w926546 Y₀ g d b₀ l) / ∏ i, z i ^ a i) := by
      rw [e]; ring
    rw [e2]
    exact w072165 (w169579 (w610154 w hw) (hloc.2.2.2.2 l))
      (w169579 hw (w155844 hloc (w771924 _ hfl)))
  rw [w376412 E hz a Finset.univ, mul_div_assoc, div_self hπ, mul_one] at h1
  have w445687 : ∏ j ∈ Finset.univ.erase m, z j ∈ Y.w461946 b q :=
    w218050.mp (prod_mem fun j _ => w218050.mpr (w490566 j))
  have h2 := w169579 h1 w445687
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), add_mul, Finset.sum_mul] at h2
  have h3 : ∑ i ∈ Finset.univ.erase m, (a i : K) * (E (z i) / z i) *
      ∏ j ∈ Finset.univ.erase m, z j ∈ Y.w461946 b q := by
    refine w218050.mp (sum_mem fun i hi => w218050.mpr ?_)
    have e : (a i : K) * (E (z i) / z i) * ∏ j ∈ Finset.univ.erase m, z j =
        (a i : K) * E (z i) * ∏ j ∈ (Finset.univ.erase m).erase i, z j := by
      rw [← Finset.mul_prod_erase _ _ hi]
      field_simp [hz i]
    rw [e]
    refine w169579 (w169579 (w175805 Y b q (natCast_mem _ _))
      (w610154 _ (w490566 i))) ?_
    exact w218050.mp (prod_mem fun j _ => w218050.mpr (w490566 j))
  have h4 : (a m : K) * E (z m) * (∏ j ∈ Finset.univ.erase m, z j) / z m ∈ Y.w461946 b q := by
    have := w036559 h2 h3
    convert this using 1
    field_simp [hz m]
    ring
  have h5 := (hloc.1 m).2.2 _ (w169579 (w175805 Y b q (natCast_mem _ _))
    (w610154 _ (w490566 m))) h4
  have ha0 : (a m : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K)]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr ham.ne')
  have hinv : ((a m : K))⁻¹ ∈ Y.w461946 b q := by
    refine w175805 Y b q ?_
    rw [← map_natCast (algebraMap k K), ← map_inv₀]
    exact Subalgebra.algebraMap_mem _ _
  have := w169579 hinv h5
  convert this using 1
  field_simp

theorem w887870 (hK : w502629 k K n) (hloc : w182612 Y₀ Y g d b₀ b q z a l) :
    ∃ (D : Fin n → Derivation k K K) (v : Module.Basis (Fin (n + 1)) K (w849910 k K)),
      (∀ m i, D m (z i) = if i = m then 1 else 0) ∧
      (∀ m, ∀ w ∈ Y.w461946 b q, D m w ∈ Y.w461946 b q) ∧
      ⇑v = w390847 (w112940 z a) D (Y.x b) ∧
      (∀ (E : Derivation k K K) (c : K), v.repr (E, c) 0 = c + E (Y.x b) / Y.x b ∧
        ∀ m : Fin n, v.repr (E, c) m.succ = E (z m) / w112940 z a m) ∧
      (∀ m, ∃ t : Y.w667821 b, t ∉ q.asIdeal ∧
        (t : K) • v m ∈ w714957 Y b (w685838 Y₀ Y g d b₀ b)) ∧
      ∀ w ∈ w714957 Y b (w685838 Y₀ Y g d b₀ b), ∀ m, v.repr w m ∈ Y.w461946 b q := by
  classical
  obtain ⟨D, hD, w886360, hsum⟩ := w389204 hK hloc
  have hζ : ∀ m, w112940 z a m ≠ 0 := fun m => by
    unfold w112940
    split_ifs
    exacts [(hloc.1 m).2.1, one_ne_zero]
  obtain ⟨v, w573381, w430188⟩ := w953878 hζ hD hsum
  refine ⟨D, v, hD, w886360, w573381, w430188, fun m => ?_, fun w hw m => ?_⟩
  · refine Fin.cases ?_ (fun m => ?_) m
    · refine ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
      rw [w573381, w390847, Fin.cons_zero, OneMemClass.coe_one, one_smul]
      refine w975492.mpr ⟨fun _ _ => zero_mem _, fun _ _ => zero_mem _, ?_⟩
      simp only [Derivation.zero_apply, zero_div, add_zero]
      exact one_mem _
    · obtain ⟨t₁, ht₁, h₁⟩ := w963601 (q := q)
        (fun i : Fin (Y.M + 1) => w112940 z a m * D m (Y.x i / Y.x b))
        (fun i => w169579 (w859298 hloc m)
          (w886360 m _ (w175805 Y b q (w834210 Y b i))))
      obtain ⟨t₂, ht₂, h₂⟩ := w963601 (q := q)
        (fun l' : Fin s => w112940 z a m * D m (w926546 Y₀ g d b₀ l') / w926546 Y₀ g d b₀ l)
        (w720664 hloc (D m) m (hD m) (w886360 m))
      refine ⟨t₁ * t₂, w302266 ht₁ ht₂, ?_⟩
      have hE : ∀ y ∈ Y.w667821 b,
          (((t₁ * t₂ : Y.w667821 b) : K) • w112940 z a m • D m) y ∈ Y.w667821 b := by
        refine w892613 _ fun i => ?_
        have e : (((t₁ * t₂ : Y.w667821 b) : K) • w112940 z a m • D m) (Y.x i / Y.x b) =
            (t₂ : K) * ((t₁ : K) * (w112940 z a m * D m (Y.x i / Y.x b))) := by
          simp only [Derivation.smul_apply, smul_eq_mul, MulMemClass.coe_mul]; ring
        rw [e]
        exact mul_mem t₂.2 (h₁ i)
      have w029106 := w259740 hloc
      rw [w573381, w390847, Fin.cons_succ, Prod.smul_mk]
      refine w975492.mpr ⟨hE, w298330 _ hE fun l' => ?_, ?_⟩
      · have e : (((t₁ * t₂ : Y.w667821 b) : K) • w112940 z a m • D m) (w926546 Y₀ g d b₀ l') =
            ((t₁ : K) * ((t₂ : K) * (w112940 z a m * D m (w926546 Y₀ g d b₀ l') /
              w926546 Y₀ g d b₀ l))) * w926546 Y₀ g d b₀ l := by
          simp only [Derivation.smul_apply, smul_eq_mul, MulMemClass.coe_mul]
          field_simp
        rw [e]
        exact (w685838 Y₀ Y g d b₀ b).smul_mem ⟨_, mul_mem t₁.2 (h₂ l')⟩
          (Submodule.subset_span ⟨l, rfl⟩)
      · have e : ((t₁ * t₂ : Y.w667821 b) : K) • -(w112940 z a m * D m (Y.x b) / Y.x b) +
            (((t₁ * t₂ : Y.w667821 b) : K) • w112940 z a m • D m) (Y.x b) / Y.x b = 0 := by
          simp only [Derivation.smul_apply, smul_eq_mul]; ring
        rw [e]
        exact zero_mem _
  · obtain ⟨E, c⟩ := w
    obtain ⟨w131366, w771924, w904687⟩ := w975492.mp hw
    refine Fin.cases ?_ (fun m => ?_) m
    · rw [(w430188 E c).1]
      exact w175805 Y b q w904687
    · rw [(w430188 E c).2 m]
      unfold w112940
      split_ifs with ham
      · exact w206842 hloc E w131366 w771924 m ham
      · rw [div_one]
        exact w872033 E w131366 (hloc.1 m).1

end w439130.w772194.v795747.w337283
