import P.M54629

set_option autoImplicit false
noncomputable section
namespace w228282.w642562.K
open Matrix Complex w810138
open w810138.w527224 (v574918 v657442 v458770 v229546 w977481 w590911)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 w357067 w418758 w488775 w497977 w538570)
open w810138.w527224.I (w791833)
open MvPolynomial (aeval)
variable {g r M m : ℕ}

theorem w821348 {F : Type} [Field F] {I : w611616 g r M m} {C X D : ℕ} {ξ : Fin m → F} {t : w642718 g r M} (h : Is I C X ξ t)
    {Q : MvPolynomial (Fin m) ℤ} (sQ : w418758 Q X (2 ^ X)) (hD : 2 * (X * X) + 2 * X + 1 + Fintype.card (w247873 g r M) ≤ D)
    (b : Bool) : ∃ U, w161086 U ∧ ∀ c ∈ U, ∃ f, w418758 f D (2 ^ D) ∧
      ξ (cond b I.u' I.u c) * aeval ξ f = cond t.isLeft 1 (ξ I.z * aeval ξ Q) ^ X := by
  classical
  have x := w418758.X (σ := Fin m)
  rcases t with ⟨U, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    refine ⟨U, h1, fun c hc => ⟨_, ((x (cond b I.χ' I.χ)).mul (w791833 (U.erase c) (cond b I.u' I.u))).mono
      (by have := Finset.card_le_univ (U.erase c); omega) (by simpa using w538570 D), ?_⟩⟩
    simp only [map_mul, map_prod, MvPolynomial.aeval_X]
    rw [mul_left_comm, Finset.mul_prod_erase U (fun c => ξ (cond b I.u' I.u c)) hc]
    cases b
    exacts [h2.trans (one_pow X).symm, h3.trans (one_pow X).symm]
  · obtain ⟨-, h2, h3, -, h5, -, h7, ⟨U, w376869, w004267⟩, -⟩ := h
    refine ⟨U, w376869, fun c hc => ?_⟩
    obtain ⟨e1, e2⟩ := h7 c (Finset.disjoint_left.1 w004267 hc)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (h3 c)
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero h2.ne'
    have := h3 (none, c₁)
    refine ⟨_, (((((x (I.u c)).pow s).mul (x (I.ρ' c))).mul ((x I.z).pow k)).mul (sQ.pow X)).mono (by omega)
      (by simpa using ((w488775.w504903 X).pow (le_refl X)).le (b := D) (by omega)), ?_⟩
    have w694113 : ξ (cond b I.u' I.u c) = ξ (I.u c) := by cases b; exacts [rfl, h5 c]
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, w694113, Sum.isLeft_inr, cond_false, mul_pow]
    rw [hs, pow_succ] at e1
    have w033666 : ξ I.z ^ X = ξ I.z ^ a c * ξ I.z ^ k := by rw [← pow_add, ← hk]
    rw [w033666]
    linear_combination ξ (I.ρ' c) * ξ I.z ^ k * aeval ξ Q ^ X * e1 + ξ I.z ^ a c * ξ I.z ^ k * aeval ξ Q ^ X * e2

theorem w857467 {L : ℕ} {a : v574918 (g + r)} (h : w720778 L a) (j : Fin r) : |a (.inr (Fin.natAdd g j))| ≤ 4 * L := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  have : b (.inr (Fin.natAdd g j)) = μ ∨ b (.inr (Fin.natAdd g j)) = 0 := by
    have h := h2 j
    have : v821038 o j = 1 ∨ v821038 o j = 0 := by
      cases o with
      | none => exact .inr rfl
      | some p => exact ite_eq_or_eq _ _ _
    rcases this with e | e <;> rw [e] at h
    exacts [.inl (by exact_mod_cast h.trans (mul_one _)), .inr (by exact_mod_cast h.trans (mul_zero _))]
  rw [h3, abs_mul]
  rcases this with e | e <;> rw [e]
  · exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  · simp
theorem w906692 {L : ℕ} {a : v574918 (g + r)} (h : w720778 L a) : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r := by
  simpa [mul_comm] using Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => w857467 h j
theorem w854784 {L : ℕ} {a : v574918 (g + r)} (h : w720778 L a) (q : ℕ) : w720778 (q * L) ((q : ℤ) • a) := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  refine ⟨(q : ℤ) • b, ⟨o, q * μ, ?_, fun j => by simp [h2, mul_assoc]⟩, fun j => by simp [h3, mul_left_comm]⟩
  rw [abs_mul, Nat.abs_cast, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)

theorem shift {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : v574918 (g + r) → F} (S : w322632 h ζ u) (d d' : ℤ)
    {a b : v574918 (g + r)} (h1 : ∀ j, a (.inr (Fin.natAdd g j)) = b (.inr (Fin.natAdd g j)))
    (h2 : ∀ i, 2 * h * d' ∣ v780494 a i - v780494 b i) (h3 : ∀ j, d ∣ a (.inl (Fin.natAdd g j)) - b (.inl (Fin.natAdd g j))) :
    ∃ n n', u a = ζ (d * n + 2 * h * d' * n') * u b := by
  choose η hη using h2
  choose k hk using h3
  obtain ⟨n, hn⟩ := w489325 S d k (b + (2 * h) • v504839 (d' • η))
  refine ⟨n, 2 * h * d' * v458770 η + v657442 (v504839 η) b, Eq.trans (congrArg u ?_) (hn.trans ?_)⟩
  · refine w220369 (fun i => ?_) (fun i => ?_) (fun i => ?_) fun i => by simp [low, h1]
    · simpa [v780494, low, Pi.single_apply, w973794, mul_assoc, sub_eq_iff_eq_add'] using hη (.inl i)
    · simpa [v780494, low, mul_assoc, sub_eq_iff_eq_add'] using hη (.inr i)
    · simpa [low, Pi.single_apply, sub_eq_iff_eq_add'] using hk i
  · rw [S.w443008, ← mul_assoc, ← S.pure.w647501, w557246.w988095, w099160, w557246.w404260]
    congr 2; ring

abbrev w962288 (g r L : ℕ) := (w613553 g → Fin (4 * L)) × (Fin r → Fin (8 * L + 1))
def v604374 {L : ℕ} (d : w962288 g r L) : v574918 (g + r) := up (fun j => (d.2 j : ℕ) - 4 * L) + v504839 fun i => ((d.1 i : ℕ) : ℤ)
theorem w855977 {F : Type} [CommRing F] {L : ℕ} (hL : 0 < L) {ζ : ℤ → F} {u : v574918 (g + r) → F} (S : w322632 (2 * (L : ℤ)) ζ u)
    {a : v574918 (g + r)} (h : w720778 L a) : ∃ (d : w962288 g r L) (k : ℤ), w720778 L (v604374 d) ∧ u a = ζ k * u (v604374 d) := by
  have h0 : (0 : ℤ) < 4 * L := by omega
  have : ∀ i, ∃ b : Fin (4 * L), 2 * (2 * (L : ℤ)) * 1 ∣ v780494 a i - (b : ℕ) := fun i => by
    have p := Int.emod_nonneg (v780494 a i) h0.ne'
    have q := Int.emod_lt_of_pos (v780494 a i) h0
    refine ⟨⟨(v780494 a i % (4 * L)).toNat, by omega⟩, v780494 a i / (4 * L), ?_⟩
    rw [Int.toNat_of_nonneg p]; linear_combination -Int.emod_add_mul_ediv (v780494 a i) (4 * L)
  choose b hb using this
  have : ∀ j, ∃ c : Fin (8 * L + 1), a (.inr (Fin.natAdd g j)) = (c : ℕ) - 4 * L := fun j => by
    have := abs_le.1 (w857467 h j)
    exact ⟨⟨(a (.inr (Fin.natAdd g j)) + 4 * L).toNat, by omega⟩, by simp only; omega⟩
  choose c hc using this
  have e : ∀ j, a (.inr (Fin.natAdd g j)) = v604374 (b, c) (.inr (Fin.natAdd g j)) := fun j => by simp [v604374, up, hc]
  obtain ⟨n, n', hn⟩ := shift S 1 1 e (fun i => by have := hb i; cases i <;> simpa [v604374, up, v780494] using this) fun _ => one_dvd _
  exact ⟨(b, c), _, h.imp fun _ h => ⟨h.1, fun j => e j ▸ h.2 j⟩, hn⟩

abbrev v593690 (g r M l : ℕ) := Fin (8 * M ^ 2) × (w613553 (g + r) × w613553 (g + r) → Fin (32 * l ^ 2))
open Classical in
def w731930 {l : ℕ} (c₀ : w529675 g M) (T : w300491 (g + r)) (d : v593690 g r M l) (a : v574918 (g + r)) : ℂ := w642562.w882505 M ^ d.1.1 *
  w204465 l c₀ T fun i => if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d.2 (i, j)).1 : ℤ)) *ᵥ a) i
theorem w494647 (w606828 : w785727) (w419095 : w055004) {l : ℕ} (lv : Lw g M) (w702372 : 0 < l) {c₀ : w529675 g M} {T : w300491 (g + r)}
    (h : T ∈ w982834 g r) (n0 : w228282.co M T (none, c₀) ≠ 0) {σ : ℂ ≃+* ℂ} (z : σ (w642562.w882505 M) = w642562.w882505 M)
    (hr : ∀ c, σ (F.v343061 (w228282.co M) (none, c₀) T c) = F.v343061 (w228282.co M) (none, c₀) T c) :
    ∃ d : v593690 g r M l, ∀ a, σ (w204465 l c₀ T a) = w731930 c₀ T d a := by
  classical
  have M0 := w651982 lv
  have w849435 : 0 < 8 * M ^ 2 := by positivity
  have w066048 : 0 < 32 * l ^ 2 := by positivity
  obtain ⟨u, mk, k, hk⟩ := w606828 g r M lv σ c₀ T h T h n0 z hr
  have w617143 : w642562.w882505 M ^ (8 * M ^ 2) = 1 := by rw [w642562.w882505]; exact_mod_cast (w292825.w922891 w849435).pow_eq_one
  replace hk := (hk l _ w066048 dvd_rfl).2
  have row := mk.row (32 * l ^ 2)
  generalize u _ = A at hk row
  have w277002 : ∀ x : ℤ, 0 ≤ x % (32 * l ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
  let d : w613553 (g + r) × w613553 (g + r) → Fin (32 * l ^ 2) := fun p => ⟨(A p.1 p.2 % (32 * l ^ 2 : ℕ)).toNat,
    (Int.toNat_lt (w277002 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
  refine ⟨(⟨_, Nat.mod_lt k w849435⟩, d), fun a => ?_⟩
  rw [hk, w731930, ← pow_eq_pow_mod k w617143]
  have cg := w292825.w907084 (K := 32 * l ^ 2) (A := A) (B := Matrix.of fun i j => ((d (i, j)).1 : ℤ)) (fun i j => by
    rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (w277002 _)]
    exact Int.dvd_self_sub_emod) a
  have e : 2 * (2 * (l : ℤ)) * (8 * l) = (32 * l ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨n, n', hn⟩ := shift (w175446 w419095 w702372 c₀ h n0) (32 * l ^ 2 : ℕ) (8 * l) (a := A *ᵥ a)
    (b := fun i => if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d (i, j)).1 : ℤ)) *ᵥ a) i)
    (fun j => by rw [if_pos ⟨j, rfl⟩]; change A _ ⬝ᵥ a = _; rw [row, single_dotProduct, one_mul])
    (fun i => by
      rw [e, v780494, v780494, Function.comp_apply, Function.comp_apply, if_neg (by cases i <;> simp [w973794])]; exact cg _)
    fun j => by rw [if_neg (by simp)]; exact cg _
  rw [hn, e, ← mul_add, w557246.w348825 (w175446 w419095 w702372 c₀ h n0).pure, w123882 w702372, one_mul]

theorem w420098 (w419095 : w055004) (tr : w975152) (w606828 : w785727) (aut : F.w781405) : w867174 := by
  intro g r M m n lv
  classical
  have M0 := w651982 lv
  obtain ⟨E, hE⟩ := w413804 w419095 tr r
  let w387513 : ℕ → ℕ := fun X => (2 * (X * X) + 2 * X + 1 + Fintype.card (w247873 g r M) + g + X) * E
  let q := Fintype.card (w613553 (g + r) × w613553 (g + r))
  have w397505 : w497977 w387513 := ((((((((w497977.const 2).mul (w497977.v011996.mul w497977.v011996)).add ((w497977.const 2).mul w497977.v011996)).add (w497977.const 1)).add
    (w497977.const _)).add (w497977.const g)).add w497977.v011996).mul (w497977.const E))
  have w747348 := (w497977.const 32).mul (w497977.v011996.pow 2)
  have w583709 := (w497977.const (8 * M ^ 2)).mul (w747348.pow q)
  obtain ⟨c, hc⟩ := (((((w397505.add (w497977.const 1)).add (w497977.v011996.mul w397505)).add ((((w497977.const 2).mul w497977.v011996).add (w497977.const 3)).mul
    w397505)).add w497977.v011996).add (w497977.v011996.mul (w747348.mul (w583709.mul w583709)))).add ((w497977.const (m + 1)).add ((w497977.const 2).mul
      ((((w497977.const 4).mul w497977.v011996).pow (g + g)).mul ((((w497977.const 8).mul w497977.v011996).add (w497977.const 1)).pow r))))
  refine ⟨c, ?_⟩
  rintro L _ _ _ I c₀ C t S X Z T ξ ev N G l ⟨w468464, w097175, ⟨Q, sQ, w137746⟩, ty, -⟩ odd ⟨⟨s1, s2, n1, w570428, w337609, w012213⟩, ok⟩
  have c1 := hc X w468464
  have c2 := hc (X + l) (by omega)
  beta_reduce at c1 c2
  have w702372 := odd.pos
  obtain ⟨w022064, sU⟩ := ok l odd
  let w : L := cond t.isLeft 1 (T 0)
  have w579066 : w ≠ 0 ∧ w357067 T w 1 1 := by
    simp only [w]; cases t.isLeft
    exacts [⟨w097175.basis.1.ne_zero 0, w357067.v910903 0⟩, ⟨one_ne_zero, w357067.v122109.mono zero_le_one le_rfl⟩]
  let U : Bool → v574918 (g + r) → L := fun b => cond b (G.U' l) (G.U l)
  have w582664 : ∀ b, cond b G.T' G.T ∈ w982834 g r ∧ w228282.co M (cond b G.T' G.T) (none, c₀) ≠ 0 ∧
      (∀ c, G.j (ξ (cond b I.u' I.u c)) = F.v343061 (w228282.co M) (none, c₀) (cond b G.T' G.T) c) ∧
      ∀ a, G.j (U b a) = w204465 l c₀ (cond b G.T' G.T) a := fun b => by
    cases b
    exacts [⟨s1, n1, fun c => (w012213 c).1, fun a => (sU a).1⟩, ⟨s2, w570428, fun c => (w012213 c).2, fun a => (sU a).2⟩]
  have hU := fun b a (ha : w720778 l a) => hE g M m c₀ (Dvd.dvd.trans ⟨16, rfl⟩ lv.1) M0 _ (w582664 b).1 (w582664 b).2.1 _ L T ξ G.j
    _ w N X _ (w387513 X) (w582664 b).2.2.1 w097175.pos w097175.le w097175.hs w579066.1 w579066.2 (by omega)
    (by simpa only [← w137746] using w821348 ty sQ le_rfl b) le_rfl l a _ w702372 (w906692 ha) ((w582664 b).2.2.2 a)
  generalize w387513 X = Y at hU c1
  have w084578 : ∀ k, G.ζ l k ∈ w455416 T := fun k => w250134.w034976.2 fun O _ => by
    obtain ⟨O, rfl⟩ := w557246.w281723 G.j O
    exact ValuationSubring.mem_comap.2 (w022064 k ▸ w869851 w702372 k O)
  have int : ∀ b a, w720778 l a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * U b a ∈ w455416 T := by
    intro b a ha e he
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show Y ≤ X ^ c by omega)
    obtain ⟨k', hk'⟩ : ∃ k', T 0 ^ e = w ^ Y * T 0 ^ k' := by
      simp only [w]
      cases h : t.isLeft
      · exact ⟨e - Y, by rw [cond_false, ← pow_add]; congr 1; simp [h] at he; omega⟩
      · exact ⟨e, by simp⟩
    have := mul_mem (hU b a ha).1 (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) k) (pow_mem (w250134.w237514 T 0) k'))
    convert this using 1
    rw [hk, hk']; ring
  have sub := fun l => IntermediateField.subset_adjoin (v436134 T)
    (Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | w720778 l a} ∪ G.U' l '' {a | w720778 l a})
  have w067778 : ∀ E : IntermediateField (v436134 T) L, w * ((2 * N) ^ Y * w ^ Y) ∈ E := fun E => by
    have : w ∈ E := by
      simp only [w]; cases t.isLeft
      exacts [E.algebraMap_mem ⟨_, w250134.w176578 T 0⟩, one_mem E]
    exact mul_mem this (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) Y) (pow_mem this Y))
  have w314287 : (N : L) ≠ 0 := Nat.cast_ne_zero.2 w097175.pos.ne'
  let x : (Fin m ⊕ Unit) ⊕ Bool × w962288 g r l → L := Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ l 1) fun p =>
    if w720778 l (v604374 p.2) then w * ((2 * N) ^ Y * w ^ Y * U p.1 (v604374 p.2)) else 0
  have eK : G.K l T ξ = IntermediateField.adjoin (v436134 T) (Set.range x) := by
    refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.2 ?_)
    · have hx : ∀ i, x i ∈ IntermediateField.adjoin (v436134 T) (Set.range x) := fun i =>
        IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
      generalize IntermediateField.adjoin (v436134 T) (Set.range x) = E at hx ⊢
      have d : ∀ k a : L, k ≠ 0 → k ∈ E → k * a ∈ E → a ∈ E := fun k a h0 hk h => by
        have := mul_mem (inv_mem hk) h
        rwa [inv_mul_cancel_left₀ h0] at this
      have a1 : ∀ k, G.ζ l k ∈ E := fun k => by
        rw [show G.ζ l k = G.ζ l 1 ^ k from G.j.injective (by rw [map_zpow₀, w022064, w022064, w292825.w574779, w292825.w574779, zpow_one])]
        exact zpow_mem (hx (.inl (.inr ()))) k
      have a2 : ∀ b a, w720778 l a → U b a ∈ E := fun b a ha => by
        obtain ⟨p, k, h1, h2⟩ := w855977 w702372 (w175446 w419095 w702372 c₀ (w582664 b).1 (w582664 b).2.1) ha
        rw [← w022064, ← (w582664 b).2.2.2, ← (w582664 b).2.2.2, ← map_mul] at h2
        have := hx (.inr (b, p))
        simp only [x, Sum.elim_inr, if_pos h1, ← mul_assoc w] at this
        rw [G.j.injective h2]
        exact mul_mem (a1 k) (d _ _ (mul_ne_zero (mul_ne_zero w579066.1 (pow_ne_zero _ (mul_ne_zero two_ne_zero w314287)))
          (pow_ne_zero _ w579066.1)) (mul_assoc w _ _ ▸ w067778 E) this)
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
      exacts [d N _ w314287 (natCast_mem E N) (hx (.inl (.inl i))), a1 k, a2 false a ha, a2 true a ha]
    · rintro _ ⟨(i | i) | ⟨b, p⟩, rfl⟩
      · exact mul_mem (natCast_mem (G.K l T ξ) N) (sub l (.inl (.inl (.inl ⟨i, rfl⟩))))
      · exact sub l (.inl (.inl (.inr ⟨1, rfl⟩)))
      · simp only [x, Sum.elim_inr]
        split_ifs with h
        · rw [← mul_assoc]
          refine mul_mem (w067778 (G.K l T ξ)) ?_
          cases b
          exacts [sub l (.inl (.inr ⟨_, h, rfl⟩)), sub l (.inr ⟨_, h, rfl⟩)]
        · exact zero_mem (G.K l T ξ)
  have al : Algebra.IsAlgebraic (v436134 T) L := w097175.basis.isAlgebraic_field
  have fd : FiniteDimensional (v436134 T) (G.K l T ξ) :=
    eK ▸ IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  refine ⟨w084578, fun a ha e he => ⟨int false a ha e he, int true a ha e he⟩, fd, ?_, ?_, _, inferInstance, x, ?_, eK, ?_⟩
  · have w066048 : 0 < 32 * l ^ 2 := by positivity
    have : NeZero (32 * l ^ 2) := ⟨w066048.ne'⟩
    have pr := w292825.w922891 w066048
    have w067778 : Countable (v436134 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
    have w809109 : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (v436134 T) L).trans
      (max_le Cardinal.mk_le_aleph0      le_rfl))
    let E := IntermediateField.adjoin    (v436134 T) (Set.range ξ)
    let K := IntermediateField.adjoin    E (Set.range (G.ζ l) ∪ G.U l '' {a | w720778 l a} ∪ G.U' l '' {a | w720778 l a})
    have e : G.K l T ξ = K.restrictScalars (v436134 T) := by
      rw [IntermediateField.adjoin_adjoin_left, w892023.K, ← Set.union_assoc, ← Set.union_assoc]
    rw [e] at fd ⊢
    have w501930 : FiniteDimensional (v436134 T) K := fd
    have w635076 : FiniteDimensional E K := Module.Finite.right (v436134 T) E K
    have rk := w292825.v894845 (D := Fin (32 * l ^ 2) × v593690 g r M l × v593690 g r M l) K (fun ι d =>
        (∀ k h, G.j (ι ⟨G.ζ l k, h⟩)     = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
        (∀ a h, G.j (ι ⟨G.U l a, h⟩)     = w731930 c₀ G.T d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' l a, h⟩) = w731930 c₀ G.T' d.2.2 a)
      (fun ι => by
        obtain ⟨s, hs⟩ := w292825.w625226 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
        replace hs : ∀ x h, G.j (ι ⟨x,   h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
        have fx : ∀ i, s (G.j (ξ i))     = G.j (ξ i) := fun i => by
          have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
          exact (hs _ (K.algebraMap_mem  ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
        obtain ⟨d, hd⟩ := w494647 w606828 w419095 lv w702372 s1 n1 (σ := s) (w337609 ▸ fx _) fun c => (w012213 c).1 ▸ fx _
        obtain ⟨d', hd'⟩ := w494647      w606828 w419095 lv w702372 s2 w570428 (σ := s) (w337609 ▸ fx _) fun c => (w012213 c).2 ▸ fx _
        obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
          rw [← map_pow, pr.pow_eq_one,  map_one])
        exact ⟨(⟨i, hi⟩, d, d'), fun     k h => by rw [hs, w022064, w292825.w574779, map_zpow₀, e],
          fun a h => by rw [hs, (sU      a).1, hd], fun a h => by rw [hs, (sU a).2, hd']⟩)
      fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
        rintro _ ((⟨k, rfl⟩ | ⟨a, _,     rfl⟩) | ⟨a, _, rfl⟩)
        exacts [G.j.injective ((h.1      _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
          G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
    refine (Module.finrank_mul_finrank   (v436134 T) E K).ge.trans (le_trans ?_ (((Nat.le_add_left _ _).trans
      (Nat.le_add_right _ _)).trans      c2))
    have w747348 : 32 * l ^ 2 ≤ 32 * (X + l) ^ 2 := by gcongr; omega
    have w583709 : Fintype.card (v593690 g r M l) ≤ 8 * M ^ 2 * (32 * (X + l) ^ 2) ^ q := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w747348 _)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
    exact Nat.mul_le_mul (w097175.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul w747348 (Nat.mul_le_mul w583709 w583709)))
  · intro l' hl'
    obtain ⟨w200568, w812793⟩ := ok l' (odd.of_dvd_nat hl')
    obtain ⟨p, rfl⟩ := exists_eq_mul_left_of_dvd hl'
    have p0 : 0 < p := Nat.pos_of_mul_pos_right w702372
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact sub _ (.inl (.inl (.inl ⟨i, rfl⟩)))
    · refine sub _ (.inl (.inl (.inr ⟨p ^ 2 * k, G.j.injective ?_⟩)))
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p0.ne'
      rw [w022064, w200568, w977481, w977481]; congr 1; push_cast; field_simp
    · exact sub _ (.inl (.inr ⟨_, w854784 ha p, G.j.injective (by rw [(sU _).1, (w812793 _).1, w202543 p0])⟩))
    · exact sub _ (.inr ⟨_, w854784 ha p, G.j.injective (by rw [(sU _).2, (w812793 _).2, w202543 p0])⟩)
  · refine le_trans ?_ ((Nat.le_add_left _ _).trans c2)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    gcongr <;> omega
  · rintro ((i | i) | ⟨b, p⟩)
    · exact (w097175.hs i).mono (by omega) ((w488775.w504903 X).le (by omega))
    · refine w357067.mono (D := 0) (B := 1) ⟨w084578 1, fun φ ρ _ _ => ?_⟩ (Nat.zero_le _) (w538570 _)
      rw [pow_zero, mul_one]
      refine (norm_eq_one_of_pow_eq_one (n := 32 * l ^ 2) ?_ (by positivity)).le
      change val φ (G.ζ l 1) ^ _ = 1
      rw [← w250134.v855644 φ (w250134.w727165 (w084578 1)), show G.ζ l 1 ^ (32 * l ^ 2) = 1 from G.j.injective (by
        rw [map_pow, w022064, w123882 w702372, map_one]), w250134.v511997]
    · simp only [x, Sum.elim_inr]
      split_ifs with h
      · exact (hU b _ h).2.mono (by omega) ((w488775.w504903 _).le (by omega))
      · exact w357067.v665726 (by positivity)

end w228282.w642562.K
