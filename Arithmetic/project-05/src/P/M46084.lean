module

public import P.M94041
public import P.M80745
public import P.M17914

@[expose] public section

noncomputable section

namespace w439130.V.w052580

open w033809

open MvPolynomial Encodable w439130.V.w618655

def w550701 {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ)
    (v : (j : Fin J) → Fin (f j) → K × K) (d : ℕ) : K :=
  if hj : d / (2 * G) < J then
    if hk : d % (2 * G) / 2 < f ⟨d / (2 * G), hj⟩ then
      if d % 2 = 0 then (v ⟨_, hj⟩ ⟨_, hk⟩).1 else (v ⟨_, hj⟩ ⟨_, hk⟩).2
    else 1
  else 1

lemma w005829 {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ)
    (v : (j : Fin J) → Fin (f j) → K × K) (d j : ℕ) (hj : j < J) (k : ℕ) (hk : k < f ⟨j, hj⟩)
    (h1 : d / (2 * G) = j) (h2 : d % (2 * G) / 2 = k) :
    w550701 G J f v d = if d % 2 = 0 then (v ⟨j, hj⟩ ⟨k, hk⟩).1 else (v ⟨j, hj⟩ ⟨k, hk⟩).2 := by
  subst h1 h2
  simp only [w550701, hj, hk, dite_true]

lemma w703552 {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ) (hf : ∀ j, f j ≤ G)
    (v : (j : Fin J) → Fin (f j) → K × K) (j : Fin J) (k : Fin (f j)) :
    w550701 G J f v (2 * G * j + 2 * k) = (v j k).1 ∧
      w550701 G J f v (2 * G * j + 2 * k + 1) = (v j k).2 := by
  have hk : (k : ℕ) < G := lt_of_lt_of_le k.2 (hf j)
  have hG : 0 < 2 * G := by omega
  have hd : ∀ e < 2, (2 * G * j + (2 * k + e)) / (2 * G) = j ∧
      (2 * G * j + (2 * k + e)) % (2 * G) / 2 = k ∧ (2 * G * j + (2 * k + e)) % 2 = e := by
    intro e he
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hG, Nat.div_eq_of_lt (by omega), zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.add_comm, mul_assoc, Nat.add_mul_mod_self_left]
      omega
  obtain ⟨w254759, w574193, w214862⟩ := hd 0 (by norm_num)
  obtain ⟨w206190, h12, h13⟩ := hd 1 (by norm_num)
  rw [Nat.add_zero] at w254759 w574193 w214862
  rw [← Nat.add_assoc] at w206190 h12 h13
  constructor
  · rw [w005829 G J f v _ j j.2 k k.2 w254759 w574193]
    simp [w214862]
  · rw [w005829 G J f v _ j j.2 k k.2 w206190 h12]
    simp [h13]

lemma w522611 {G J j m : ℕ} (hj : j < J) (hm : m ≤ G) : 2 * G * j + 2 * m ≤ 2 * G * J := by
  have h := Nat.mul_le_mul_left (2 * G) (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ] at h
  omega

lemma w090614 {α β : Type} (p : β → α → Bool) (Q : β → Prop) (l : List α)
    (h : ∀ x ∈ l, ∃ y, p y x = true ∧ Q y) :
    ∃ w660904 : List β, w660904.length = l.length ∧ (w660904.zip l).all (fun q => p q.1 q.2) = true ∧
      ∀ y ∈ w660904, Q y := by
  induction l with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons x l ih =>
    obtain ⟨y, hy, hQ⟩ := h x List.mem_cons_self
    obtain ⟨w660904, hlen, w264725, hQs⟩ := ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    refine ⟨y :: w660904, by simp [hlen], by simp [hy, w264725], ?_⟩
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hQ
    · exact hQs z hz

lemma w023763 (hL : w173926) {K : Type} [Field K] [CharZero K] (a B : ℕ)
    (ζ : ℕ → K) (w205746 : List (List ℕ)) (w239411 : a ≤ B)
    (hpos : ∀ (i : ℕ) (hi : i < w205746.length), ∀ m ∈ w205746[i], a ≤ m ∧ m < B ∧ ζ m ≠ 0)
    (hcov : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ (i : ℕ) (hi : i < w205746.length), ∀ m ∈ w205746[i], (ζ m)⁻¹ ∈ O) :
    ∀ ch ∈ w205746.sections, ∃ c : v107705 × v107705,
      (c.1.v551558 a && c.2.w692196 a ch && c.2.all fun m => m.2.any (a ≤ ·)) = true ∧
        w066001 (c.1.v121055 c.2) ∈ supported ℤ (Set.Iio B) ∧
          aeval ζ (w066001 (c.1.v121055 c.2)) = 0 := by
  intro ch hch
  have hF := List.mem_sections.1 hch
  have hlen : ch.length = w205746.length := hF.length_eq
  have hmem : ∀ (i : ℕ) (hi : i < ch.length), ch[i] ∈ w205746[i] := fun i hi => by
    simpa using hF.get hi (by omega)
  have w700477 : ∀ i ∈ ch, a ≤ i ∧ i < B := by
    intro i hi
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hi
    obtain ⟨h1, h2, -⟩ := hpos i' (by omega) _ (hmem i' hi')
    exact ⟨h1, h2⟩
  have hcov' : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ j : Fin ch.length, (ζ ch[j])⁻¹ ∈ O := by
    intro O hO
    obtain ⟨i, hi, h⟩ := hcov O hO
    exact ⟨⟨i, by omega⟩, h _ (hmem i (by omega))⟩
  have hxz : ∀ j : Fin ch.length, (ζ ch[j])⁻¹ * ζ ch[j] = 1 := fun j =>
    inv_mul_cancel₀ (hpos j (by omega) _ (hmem j j.2)).2.2
  obtain ⟨e, P, he, w577635, w022361, hsupp, w107972⟩ :=
    w831161 hL a B ζ ch w700477 w239411 (fun j => (ζ ch[j])⁻¹) hxz hcov'
  exact ⟨(e, P), by simp [he, w577635, w022361], hsupp, w107972⟩

theorem w422857 : w501636 := by
  intro hL K _ _ a n ξ W hWs w547309 w441061 w762077 J A hA
  classical
  have w855606 : ∀ j, ∃ C' : w624375 (fun i : Fin a => ξ i) n, w770160 (A j) C' ∧
      ∀ t : Fin (a + n + 1), ∃ i j k, C'.x j * ξ t = C'.x i - C'.x k :=
    fun j => w510115 (A j) (fun t : Fin (a + n + 1) => ξ t)
  choose C w033160 w942579 using w855606
  set G := Finset.univ.sup fun j => n + (C j).s with w281082
  have hG : ∀ j, n + (C j).s ≤ G := fun j =>
    Finset.le_sup (f := fun j => n + (C j).s) (Finset.mem_univ j)
  set L := 2 * G * J with w842274
  set v : (j : Fin J) → Fin (n + (C j).s) → K × K := fun j k =>
    ((C j).x (finSumFinEquiv.symm k), ((C j).x (finSumFinEquiv.symm k))⁻¹) with w573381
  set κ : ℕ → K := w550701 G J (fun j => n + (C j).s) v with hκ
  set ζ : ℕ → K := fun t => if t ≤ a + n then ξ t else κ (t - (a + n + 1)) with hζ
  have w370597 : ∀ t ≤ a + n, ζ t = ξ t := fun t ht => by simp [hζ, ht]
  have w600908 : ∀ d, ζ (a + n + 1 + d) = κ d := fun d => by
    have h : ¬ a + n + 1 + d ≤ a + n := by omega
    simp only [hζ, h, ite_false]
    congr 1
    omega
  have w763468 : ∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ζ f = aeval ξ f := fun f hf =>
    w074295 ζ ξ (fun t ht => w370597 t (by simp only [Set.mem_Iio] at ht; omega))
      f hf
  have w646015 : ∀ f ∈ supported ℤ (Set.Iio (a + n)), aeval ζ f = aeval ξ f := fun f hf =>
    w763468 f (supported_mono (Set.Iio_subset_Iio (Nat.le_succ _)) hf)
  have w568858 : ∀ (j : Fin J) (k : Fin (n + (C j).s)),
      ζ (a + n + 1 + 2 * G * j + 2 * k) = (C j).x (finSumFinEquiv.symm k) ∧
        ζ (a + n + 1 + 2 * G * j + 2 * k + 1) = ((C j).x (finSumFinEquiv.symm k))⁻¹ := by
    intro j k
    obtain ⟨h1, h2⟩ := w703552 G J (fun j => n + (C j).s) hG v j k
    have e1 : a + n + 1 + 2 * G * j + 2 * k = a + n + 1 + (2 * G * j + 2 * k) := by ring
    have e2 : a + n + 1 + 2 * G * j + 2 * k + 1 = a + n + 1 + (2 * G * j + 2 * k + 1) := by ring
    rw [e2, e1, w600908, w600908]
    exact ⟨h1, h2⟩
  obtain ⟨w333408, w673740, w894813⟩ := w748166 hL W (a + n + 1) [] fun i hi =>
    Or.inl (by simpa using mem_supported.1 hWs hi)
  choose D p hD hp w258240 w238492 using w762077
  set fr : List (v107705 × v107705) :=
    List.ofFn fun d : Fin L => (w308984 hL (D (κ d)), w308984 hL (p (κ d))) with hfr
  have w927190 : fr.length = L := List.length_ofFn
  have w955503 : ∀ d : Fin fr.length, fr[d] = (w308984 hL (D (κ d)), w308984 hL (p (κ d))) :=
    fun d => by simp [hfr]
  have w981196 : ∀ d : Fin fr.length, w066001 fr[d].1 = D (κ d) := fun d => by
    rw [w955503, w264803]
  have w268295 : ∀ d : Fin fr.length, w066001 fr[d].2 = p (κ d) := fun d => by
    rw [w955503, w264803]
  have hD' : ∀ d : Fin fr.length, w066001 fr[d].1 ∈ supported ℤ (Set.Iio (a + n)) := fun d => by
    rw [w981196]; exact hD _
  have hp' : ∀ d : Fin fr.length, w066001 fr[d].2 ∈ supported ℤ (Set.Iio (a + n + 1)) :=
    fun d => by rw [w268295]; exact hp _
  have w339700 : ∀ d : Fin fr.length, aeval ζ (w066001 fr[d].1) ≠ 0 := fun d => by
    rw [w981196, w646015 _ (hD _)]; exact w258240 _
  have w591991 : ∀ d : Fin fr.length,
      aeval ζ (w066001 fr[d].1) * ζ (a + n + 1 + d) = aeval ζ (w066001 fr[d].2) := fun d => by
    rw [w981196, w268295, w646015 _ (hD _), w763468 _ (hp _), w600908]
    exact w238492 _
  have w046760 : aeval ζ (w066001 w333408) = 0 := by rw [w673740, w763468 _ hWs]; exact w547309
  have w759481 : ∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ζ f = 0 → w066001 w333408 ∣ f :=
    fun f hf h0 => by rw [w673740]; exact w441061 f hf (by rw [← w763468 f hf]; exact h0)
  have hy : ∀ i : Fin a, ζ i = (fun i : Fin a => ξ i) i := fun i => w370597 i (by omega)
  have w003287 : ∀ j : Fin J, ∃ CC : w659906, CC.w083519 = (List.finRange (n + (C j).s)).map
        (fun k : Fin (n + (C j).s) => a + n + 1 + 2 * G * j + 2 * (k : ℕ)) ∧
      CC.v022429 a (a + n) = true ∧ ∀ q ∈ CC.w910599,
        w066001 q ∈ supported ℤ (Set.Iio (a + n + 1 + 2 * G * j + 2 * (n + (C j).s))) ∧
          aeval ζ (w066001 q) = 0 := by
    intro j
    refine w674544 hL a n (a + n + 1 + 2 * G * j) ζ _ hy (C j) (by omega) ?_ ?_ ?_
    · intro i
      rw [w922939]
      have := (w568858 j (finSumFinEquiv i)).1
      rwa [Equiv.symm_apply_apply] at this
    · intro i
      rw [w922939]
      have := (w568858 j (finSumFinEquiv i)).2
      rwa [Equiv.symm_apply_apply] at this
    · intro t
      rw [w370597 t (by omega)]
      exact w942579 j t
  choose CC w615071 w034146 w019149 using w003287
  set w205746 : List (List ℕ) := (List.ofFn CC).map fun C => C.w083519.map (· + 1) with w274997
  have w624864 : w205746.length = J := by simp [w274997]
  have w113068 : ∀ (i : ℕ) (hi : i < w205746.length), ∀ m ∈ w205746[i],
      ∃ k : Fin (n + (C ⟨i, w624864 ▸ hi⟩).s), m = a + n + 1 + 2 * G * i + 2 * k + 1 := by
    intro i hi m hm
    simp only [w274997, List.getElem_map, List.getElem_ofFn, w615071, List.map_map, List.mem_map,
      List.mem_finRange, true_and, Function.comp_apply] at hm
    obtain ⟨k, rfl⟩ := hm
    exact ⟨k, rfl⟩
  have w587924 : ∀ (i : ℕ) (hi : i < w205746.length), ∀ m ∈ w205746[i],
      a ≤ m ∧ m < a + n + 1 + fr.length ∧ ζ m ≠ 0 := by
    intro i hi m hm
    obtain ⟨k, rfl⟩ := w113068 i hi m hm
    have h1 := w522611 (G := G) (w624864 ▸ hi) (hG ⟨i, w624864 ▸ hi⟩)
    have h2 := k.2
    have h3 := (w568858 ⟨i, w624864 ▸ hi⟩ k).2
    refine ⟨by omega, by rw [w927190]; omega, ?_⟩
    rw [h3]
    exact inv_ne_zero ((C _).ne _)
  have w303682 : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ (i : ℕ) (hi : i < w205746.length), ∀ m ∈ w205746[i], (ζ m)⁻¹ ∈ O := by
    intro O hO
    have w494166 : ∀ c ∈ gen (fun i : Fin a => ξ i), c ∈ O := by
      have : (fun i : Fin a => ζ i) = fun i : Fin a => ξ i := funext hy
      rwa [this] at hO
    obtain ⟨w271445, hj0⟩ := hA O w494166
    have hC := (w033160 w271445).2 O w494166 hj0
    refine ⟨w271445, by omega, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := w113068 w271445 (by omega) m hm
    rw [(w568858 ⟨w271445, by omega⟩ k).2, inv_inv]
    exact hC _
  have w779278 := w023763 hL a (a + n + 1 + fr.length) ζ w205746 (by omega) w587924 w303682
  obtain ⟨w626871, w320850, w801783, w443890⟩ := w090614
    (fun (c : v107705 × v107705) (ch : List ℕ) =>
      c.1.v551558 a && c.2.w692196 a ch && c.2.all fun m => m.2.any (a ≤ ·))
    (fun c => w066001 (c.1.v121055 c.2) ∈ supported ℤ (Set.Iio (a + n + 1 + fr.length)) ∧
      aeval ζ (w066001 (c.1.v121055 c.2)) = 0) w205746.sections w779278
  have w679406 : ∀ q ∈ w706430.w910599 (w333408, fr, List.ofFn CC, w626871, []),
      w066001 q ∈ supported ℤ (Set.Iio (a + n + 1 + fr.length)) ∧ aeval ζ (w066001 q) = 0 := by
    intro q hq
    simp only [w706430.w910599, List.mem_append, List.mem_flatMap, List.mem_ofFn,
      List.mem_map] at hq
    rcases hq with ⟨w640423, ⟨j, rfl⟩, w226671⟩ | ⟨c, hc, rfl⟩
    · obtain ⟨h1, h2⟩ := w019149 j q w226671
      refine ⟨supported_mono (Set.Iio_subset_Iio ?_) h1, h2⟩
      have := w522611 (G := G) j.2 (hG j)
      rw [w927190]
      omega
    · exact w443890 c hc
  obtain ⟨w794740, w798377, w957092⟩ := w421472
    (fun (cert : v107705 × List v107705) q => cert.1.v551558 (a + n) &&
      ((cert.1.mul q).v121055
        (v107705.v580090 cert.2 (w706430.equations (w333408, fr, [], [], []) (a + n)))).v450230)
    (w706430.w910599 (w333408, fr, List.ofFn CC, w626871, [])) fun q hq => by
      obtain ⟨h1, h2⟩ := w679406 q hq
      obtain ⟨cert, hc1, w009678⟩ := w576342 hL (a + n) ζ w333408 fr hD' hp' w339700 w046760 w591991 w759481
        q h1 h2
      exact ⟨cert, by simp [hc1, w009678]⟩
  refine ⟨(w333408, fr, List.ofFn CC, w626871, w794740), w673740, ?_⟩
  simp only [w706430.check, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨w894813, ?_⟩, ?_⟩, w320850⟩, w801783⟩, w798377⟩, w957092⟩
  · rw [List.all_eq_true]
    intro d hd
    obtain ⟨d, rfl⟩ := List.mem_ofFn.1 hd
    simp only [Bool.and_eq_true]
    refine ⟨?_, w323384 hL _ _ _ fun i hi => Or.inl (by simpa using mem_supported.1 (hp _) hi)⟩
    simp only [v107705.v551558, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨w323384 hL _ _ _ fun i hi => Or.inl (by simpa using mem_supported.1 (hD _) hi), ?_⟩
    have : ¬ (w308984 hL (D (κ d))).v450230 = true := by
      rw [w975827 hL, w264803]
      intro h0
      exact w258240 _ (by rw [h0, map_zero])
    simpa using this
  · rw [List.all_eq_true]
    intro C' hC'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hC'
    exact w034146 j


end w439130.V.w052580
