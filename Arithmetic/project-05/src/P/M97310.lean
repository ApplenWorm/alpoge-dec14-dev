module
public import P.M56592
public import P.M60907
public import P.M55527
public import P.M43385

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w867066
open NumberField Height Module MvPolynomial w439130.V

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def v160903 (Φ : ω.w126505 o ξ) : List (Fin Φ.n) → K → List (Fin Φ.n × K)
  | [], _ => []
  | j :: w, g => (j, w154780 Φ w g) :: v160903 Φ w g

theorem w352951 (Φ : ω.w126505 o ξ) (w : List (Fin Φ.n)) (g : K) :
    (v160903 Φ w g).length = w.length := by
  induction w with
  | nil => rfl
  | cons j w ih => simp [v160903, ih]

theorem w517375 {F : Type} [Field F] (z : v294081 K F) {y : K} (h : z.val y ≠ 0) : y ∈ z.A := by
  by_contra hy
  exact h (by simp [v294081.val, hy])

theorem telescope (Φ : ω.w126505 o ξ) {F : Type} [Field F] (z : v294081 K F) (v : AbsoluteValue F ℝ)
    (w : List (Fin Φ.n)) (g : K)
    (hA : ∀ p ∈ v160903 Φ w g, p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A)
    (h0 : z.val (w154780 Φ w g) ≠ 0) :
    (∀ p ∈ v160903 Φ w g, Φ.D p.1 p.2 ≠ 0) ∧ z.val g ≠ 0 ∧
      -Real.log (v (z.val g)) = ((v160903 Φ w g).map fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum -
        Real.log (v (z.val (w154780 Φ w g))) := by
  induction w with
  | nil => exact ⟨by simp [v160903], h0, by simp [v160903]⟩
  | cons j w ih =>
    have hu := hA (j, w154780 Φ w g) List.mem_cons_self
    have w575570 : z.val (Φ.D j (w154780 Φ w g)) ≠ 0 := h0
    have w327823 : Φ.D j (w154780 Φ w g) ≠ 0 := fun h => w575570 (by rw [h, z.v767216])
    have hu0 : w154780 Φ w g ≠ 0 := fun h => w327823 (by rw [h, map_zero])
    have hmul : z.val (Φ.D j (w154780 Φ w g) / w154780 Φ w g) * z.val (w154780 Φ w g) =
        z.val (Φ.D j (w154780 Φ w g)) := by
      rw [← z.v939105 hu.2.1 hu.1, div_mul_cancel₀ _ hu0]
    have hzu : z.val (w154780 Φ w g) ≠ 0 := fun h => w575570 (by rw [← hmul, h, mul_zero])
    have hq : z.val (Φ.D j (w154780 Φ w g) / w154780 Φ w g) ≠ 0 := fun h => w575570 (by rw [← hmul, h, zero_mul])
    obtain ⟨ih1, ih2, ih3⟩ := ih (fun p hp => hA p (List.mem_cons_of_mem _ hp)) hzu
    refine ⟨fun p hp => ?_, ih2, ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact w327823
      · exact ih1 p hp
    · rw [show v160903 Φ (j :: w) g = (j, w154780 Φ w g) :: v160903 Φ w g from rfl, List.map_cons, List.sum_cons, ih3,
        w392915, ← hmul, map_mul, Real.log_mul (v.pos hq).ne' (v.pos hzu).ne']
      ring

theorem w963107 {α : Type} {p : α → Prop} (l : List α) (h : ∀ a ∈ l, p a) :
    ∃ L : List {a // p a}, L.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨L, hL⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact ⟨⟨a, h a List.mem_cons_self⟩ :: L, by simp [hL]⟩

theorem w525857 {α : Type} (L : List α) (f : α → ℝ) {N : ℕ} (hN : L.length ≤ N) :
    ∑ s ∈ Finset.range N, ((L[s]?).map f).getD 0 = (L.map f).sum := by
  induction L generalizing N with
  | nil => simp
  | cons a L ih =>
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
      List.map_cons, List.sum_cons]
    rw [ih (by simpa using hN)]
    ring

theorem w306198 {p : MvPolynomial (Fin (r + 1)) k} {e : ℕ} (hp : p.IsHomogeneous e) (c : K)
    (x : Fin (r + 1) → K) : aeval (fun l => c * x l) p = c ^ e * aeval x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have w795580 := hp (mem_support_iff.mp hα)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at w795580
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w805221 {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k) {e : ℕ} {i : ι'}
    (hσ : (σ i).IsHomogeneous e) {b : Fin (r + 1)} (hb : ξ b ≠ 0) :
    aeval ξ (σ i) = w626054 ξ σ b i * ξ b ^ e := by
  have h : ξ = fun l => ξ b * (ξ l / ξ b) := funext fun l => by field_simp
  rw [w626054, mul_comm]
  conv_lhs => rw [h]
  exact w306198 hσ _ _

theorem w783169 (Φ : ω.w126505 o ξ) {ι' : Type} [Finite ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    {e : ℕ} (hσ : ∀ i, (σ i).IsHomogeneous e) {F : Type} [Field F] (z : v294081 K F) (v : AbsoluteValue F ℝ)
    (b : Fin (r + 1)) (hb : ∀ l, v (z.val (ξ l)) ≤ v (z.val (ξ b))) (w055743 : z.val (ξ b) ≠ 0)
    (y : ι' × List (Fin Φ.n)) (hcf : w626054 ξ σ b y.1 ∈ z.A)
    (hA : ∀ p ∈ v160903 Φ y.2 (w626054 ξ σ b y.1), p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A)
    {κ : ℝ} (hy : 1 ≤ κ * v (z.val (w154780 Φ y.2 (w626054 ξ σ b y.1)))) :
    Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
      ((v160903 Φ y.2 (w626054 ξ σ b y.1)).map fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum +
        Real.log κ := by
  have w203463 : ξ b ∈ z.A := w517375 z w055743
  have w529691 : ξ b ≠ 0 := fun h => w055743 (by rw [h, z.v767216])
  have hw0 : z.val (w154780 Φ y.2 (w626054 ξ σ b y.1)) ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero] at hy
    linarith
  obtain ⟨-, hg0, w427663⟩ := telescope Φ z v y.2 _ hA hw0
  have w398848 := v.pos hw0
  have hκ : 0 < κ := by
    by_contra h
    push_neg at h
    nlinarith
  have w595197 : -Real.log (v (z.val (w154780 Φ y.2 (w626054 ξ σ b y.1)))) ≤ Real.log κ := by
    have := Real.log_le_log (by norm_num) hy
    rw [Real.log_one, Real.log_mul hκ.ne' w398848.ne'] at this
    linarith
  have w437185 : 0 < v (z.val (ξ b)) := v.pos w055743
  have hsup : (⨆ l, v (z.val (ξ l))) = v (z.val (ξ b)) :=
    le_antisymm (ciSup_le hb) (le_ciSup (f := fun l => v (z.val (ξ l))) (Set.finite_range _).bddAbove b)
  have w036682 : z.val (aeval ξ (σ y.1)) = z.val (w626054 ξ σ b y.1) * z.val (ξ b) ^ e := by
    rw [w805221 σ (hσ y.1) w529691, z.v939105 hcf (pow_mem w203463 e), z.v855644 w203463]
  have w454800 : 0 < v (z.val (w626054 ξ σ b y.1)) := v.pos hg0
  have w056908 : 0 < v (z.val (w626054 ξ σ b y.1)) * v (z.val (ξ b)) ^ e := mul_pos w454800 (pow_pos w437185 e)
  have hle : v (z.val (w626054 ξ σ b y.1)) * v (z.val (ξ b)) ^ e ≤ ⨆ i, v (z.val (aeval ξ (σ i))) := by
    rw [← map_pow, ← map_mul, ← w036682]
    exact le_ciSup (f := fun i => v (z.val (aeval ξ (σ i)))) (Set.finite_range _).bddAbove y.1
  have hc0 := w454800.ne'
  have w966046 := (pow_pos w437185 e).ne'
  rw [hsup]
  calc Real.log (v (z.val (ξ b)) ^ e / ⨆ i, v (z.val (aeval ξ (σ i))))
      ≤ Real.log (v (z.val (ξ b)) ^ e / (v (z.val (w626054 ξ σ b y.1)) * v (z.val (ξ b)) ^ e)) :=
        Real.log_le_log (div_pos (pow_pos w437185 e) (lt_of_lt_of_le w056908 hle))
          (div_le_div_of_nonneg_left (pow_pos w437185 e).le w056908 hle)
    _ = -Real.log (v (z.val (w626054 ξ σ b y.1))) := by
        rw [show v (z.val (ξ b)) ^ e / (v (z.val (w626054 ξ σ b y.1)) * v (z.val (ξ b)) ^ e) =
          (v (z.val (w626054 ξ σ b y.1)))⁻¹ by field_simp, Real.log_inv]
    _ ≤ _ := by rw [w427663]; linarith

end w867066

open NumberField Module MvPolynomial w439130.V

theorem w187753 : w867066 := by
  intro w114902 k _ _ r ι ρ hρ ω K _ _ o ξ Φ ι' _ σ e hσ hNO
  classical
  haveI : Fintype ι' := Fintype.ofFinite ι'
  have hrel := fun b (hb : ξ b ≠ 0) => w867066.w131308 Φ σ hNO b hb
  choose Y 𝒢 cs M hY using hrel
  let w461455 : Fin (r + 1) → Finset (ι' × List (Fin Φ.n)) := fun b => if hb : ξ b ≠ 0 then Y b hb else ∅
  let w333518 : Fin (r + 1) → Finset K := fun b => if hb : ξ b ≠ 0 then 𝒢 b hb else ∅
  let w601230 : Fin (r + 1) → Finset k := fun b => if hb : ξ b ≠ 0 then cs b hb else ∅
  let w801339 : Fin (r + 1) → ℕ := fun b => if hb : ξ b ≠ 0 then M b hb else 0
  let w178406 : Finset (Fin (r + 1) × (ι' × List (Fin Φ.n))) :=
    Finset.univ.biUnion fun b => (w461455 b).image fun y => (b, y)
  let N : ℕ := ∑ p ∈ w178406, p.2.2.length
  let w665302 : Finset (Fin Φ.n × K) :=
    w178406.biUnion fun p => (w867066.v160903 Φ p.2.2 (w867066.w626054 ξ σ p.1 p.2.1)).toFinset
  let S' : Finset (Fin Φ.n × K) := w665302.filter fun p => Φ.D p.1 p.2 ≠ 0
  let w899766 : Finset k := insert 1 (Finset.univ.biUnion w601230)
  obtain ⟨R, w654770, hR, w717718, hcons⟩ := w867066.w147511 w899766
  let w989147 : ℕ := 1 + ∑ b, w801339 b
  let w862875 : Finset K := Finset.univ.biUnion w333518 ∪ Finset.univ.image ξ ∪
    Finset.univ.biUnion (fun b => Finset.univ.image fun l => ξ l / ξ b) ∪
    Finset.univ.biUnion (fun b => Finset.univ.image fun i => w867066.w626054 ξ σ b i) ∪
    w665302.biUnion fun p => {p.2, Φ.D p.1 p.2 / p.2, Φ.D p.1 p.2}
  have w740289 := w114902 k r ι ρ hρ ω K o ξ Φ {p // p ∈ S'} (fun β => β.1.2) (fun β => β.1.1)
    fun β => (Finset.mem_filter.1 β.2).2
  have hsum := w473788.v721114.v078602 (P := fun _ => _) (Finset.range N) fun _ _ => w740289
  refine ⟨N, hsum.mono w862875 0 fun d => ⟨d * (Real.log (w989147 * w654770) + Real.log R), ?_⟩⟩
  intro F _ _ hd z hz hk t ⟨T, ht⟩
  have w893298 : ∀ b (hb : ξ b ≠ 0), ∀ g ∈ 𝒢 b hb, g ∈ z.A := fun b hb g hg =>
    hz g (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by rw [show w333518 b = 𝒢 b hb from dif_pos hb]; exact hg⟩)))))
  have w454211 : ∀ b l, ξ l / ξ b ∈ z.A := fun b l =>
    hz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, Finset.mem_image_of_mem (fun l => ξ l / ξ b) (Finset.mem_univ l)⟩))))
  have w164832 : ∀ b i, w867066.w626054 ξ σ b i ∈ z.A := fun b i =>
    hz _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _,
      Finset.mem_image_of_mem (fun i => w867066.w626054 ξ σ b i) (Finset.mem_univ i)⟩)))
  have w936986 : ∀ p ∈ w665302, p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A := fun p hp =>
    ⟨hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩)),
      hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩)),
      hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩))⟩
  have w128058 : ∀ b (hb : ξ b ≠ 0), ∀ y ∈ Y b hb, (b, y) ∈ w178406 := fun b hb y hy =>
    Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by
      rw [show w461455 b = Y b hb from dif_pos hb]; exact Finset.mem_image_of_mem _ hy⟩
  have w222433 : ∀ q ∈ w178406, ∀ p ∈ w867066.v160903 Φ q.2.2 (w867066.w626054 ξ σ q.1 q.2.1),
      p ∈ w665302 := fun q hq p hp => Finset.mem_biUnion.2 ⟨q, hq, List.mem_toFinset.2 hp⟩
  let φ : k →+* F :=
    { toFun := fun c => z.val (algebraMap k K c)
      map_one' := by rw [map_one, z.v511997]
      map_mul' := fun a b => by rw [map_mul, z.v939105 (hk a) (hk b)]
      map_zero' := by rw [map_zero, z.v767216]
      map_add' := fun a b => by rw [map_add, z.v854966 (hk a) (hk b)] }
  have key : ∀ (f : F → ℝ) (v : AbsoluteValue F ℝ), (∀ x, f x = v x) → ∀ μ : ℝ, 1 ≤ μ →
      (∀ c ∈ w899766, f (z.val (algebraMap k K c)) ≤ μ) →
      ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
        Real.log ((⨆ l, f (z.val (ξ l))) ^ e / ⨆ i, f (z.val (aeval ξ (σ i)))) ≤
          (L.map fun β => Real.log (f (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log (w989147 * μ) ∧
        (IsNonarchimedean v → Real.log ((⨆ l, f (z.val (ξ l))) ^ e / ⨆ i, f (z.val (aeval ξ (σ i)))) ≤
          (L.map fun β => Real.log (f (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log μ) := by
    intro f v hf μ hμ hc
    obtain rfl : f = ⇑v := funext hf
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun l => v (z.val (ξ l))) Finset.univ_nonempty
    have w313712 : v (z.val (ξ o)) = 1 := by rw [Φ.w821796.2.1, z.v511997, map_one]
    have w055743 : z.val (ξ b) ≠ 0 := fun h => by
      have := hbmax o (Finset.mem_univ _)
      rw [w313712, h, map_zero] at this
      linarith
    have w203463 := w867066.w517375 z w055743
    have w529691 : ξ b ≠ 0 := fun h => w055743 (by rw [h, z.v767216])
    have hX := v.pos w055743
    have w502249 : ∀ l, v (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
      have h := z.v939105 (w454211 b l) w203463
      rw [div_mul_cancel₀ _ w529691] at h
      have := hbmax l (Finset.mem_univ _)
      rw [h, map_mul] at this
      nlinarith
    have hcs : ∀ c ∈ cs b w529691, v (z.val (algebraMap k K c)) ≤ μ := fun c hc' =>
      hc c (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by
        rw [show w601230 b = cs b w529691 from dif_pos w529691]; exact hc'⟩))
    obtain ⟨y, w315501, hy1, hy2⟩ := hY b w529691 F z (w893298 b w529691) hk v μ hμ hcs w502249
    have hq := w128058 b w529691 y w315501
    have w771466 := fun p hp => w936986 p (w222433 (b, y) hq p hp)
    have w022696 : z.val (w867066.w154780 Φ y.2 (w867066.w626054 ξ σ b y.1)) ≠ 0 := fun h => by
      rw [h, map_zero, mul_zero] at hy1
      linarith
    obtain ⟨hD, -, -⟩ := w867066.telescope Φ z v y.2 _ w771466 w022696
    have w903681 : ∀ p ∈ w867066.v160903 Φ y.2 (w867066.w626054 ξ σ b y.1), p ∈ S' := fun p hp =>
      Finset.mem_filter.2 ⟨w222433 (b, y) hq p hp, hD p hp⟩
    obtain ⟨L, hL⟩ := w867066.w963107 _ w903681
    have w168498 : (L.map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum =
        ((w867066.v160903 Φ y.2 (w867066.w626054 ξ σ b y.1)).map
          fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum := by
      rw [← hL, List.map_map]
      rfl
    refine ⟨L, ?_, ?_, ?_⟩
    · rw [← List.length_map (f := Subtype.val), hL, w867066.w352951]
      exact Finset.single_le_sum (f := fun p : Fin (r + 1) × (ι' × List (Fin Φ.n)) => p.2.2.length)
        (fun _ _ => Nat.zero_le _) hq
    · rw [w168498]
      have w625586 : (M b w529691 : ℝ) ≤ w989147 := by
        have h1 := Finset.single_le_sum (f := w801339) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        rw [show w801339 b = M b w529691 from dif_pos w529691] at h1
        have : M b w529691 ≤ w989147 := by show M b w529691 ≤ 1 + ∑ b, w801339 b; omega
        exact_mod_cast this
      have hpos : 0 < (M b w529691 : ℝ) * μ := by
        by_contra h
        push_neg at h
        nlinarith [v.pos w022696]
      have := w867066.w783169 Φ σ hσ z v b (fun l => hbmax l (Finset.mem_univ l)) w055743 y (w164832 b y.1)
        w771466 hy1
      have w463900 : Real.log ((M b w529691 : ℝ) * μ) ≤ Real.log ((w989147 : ℝ) * μ) :=
        Real.log_le_log hpos (mul_le_mul_of_nonneg_right w625586 (by linarith))
      linarith
    · intro hnon
      rw [w168498]
      exact w867066.w783169 Φ σ hσ z v b (fun l => hbmax l (Finset.mem_univ l)) w055743 y (w164832 b y.1)
        w771466 (hy2 hnon)
  have hinf : ∀ v : InfinitePlace F, ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
      Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        (L.map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log (w989147 * w654770) := fun v =>
    let ⟨L, hL, h1, _⟩ := key v v.1 (fun _ => rfl) w654770 w717718 fun c hc => (hcons F φ).2 v c hc
    ⟨L, hL, h1⟩
  have hfin : ∀ w : FinitePlace F, ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
      Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) ≤
        (L.map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum - Real.log (w (R : F)) := by
    intro w
    have w157310 : 0 < w (R : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hR.ne')
    have hR1 : w (R : F) ≤ 1 := by
      have := (hcons F φ).1 w 1 (Finset.mem_insert_self _ _)
      rwa [map_one, map_one, one_mul] at this
    obtain ⟨L, hL, -, h2⟩ := key w w.1 (fun _ => rfl) (1 / w (R : F)) (by rw [le_div_iff₀ w157310]; linarith)
      (fun c hc => by rw [le_div_iff₀ w157310]; exact (hcons F φ).1 w c hc)
    refine ⟨L, hL, ?_⟩
    have := h2 fun x y => w.add_le x y
    rwa [one_div, Real.log_inv, ← sub_eq_add_neg] at this
  choose w829584 w364312 using hinf
  choose w084172 w836084 using hfin
  let w403562 : Option {p // p ∈ S'} → F := fun β => β.elim 1 fun β => z.val (Φ.D β.1.1 β.1.2 / β.1.2)
  let w916375 : Option {p // p ∈ S'} → Unit → F := fun β _ => β.elim 1 fun β => z.val β.1.2
  let a : ℕ → InfinitePlace F → Option {p // p ∈ S'} := fun s v => (w829584 v)[s]?
  let w128421 : ℕ → FinitePlace F → Option {p // p ∈ S'} := fun s w => if w ∈ T then (w084172 w)[s]? else none
  let fs : ℕ → ℝ := fun s => w439130.V.w449595 w403562 w916375 (a s) (w128421 s)
  refine ⟨∑ s ∈ Finset.range N, fs s, ⟨fs, fun s _ => ⟨a s, w128421 s, rfl⟩, le_rfl⟩, ?_⟩
  have hs : ∀ s, ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (((w829584 v)[s]?).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 +
      ∑ w ∈ T, ((((w084172 w)[s]?).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 -
        (((w084172 w)[s]?).map fun _ => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)).getD 0) ≤ fs s := by
    intro s
    simp only [fs, w439130.V.w449595]
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) ?_
    · congr 1
      cases h : (w829584 v)[s]? <;> simp [a, w403562, h]
    · rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
      · refine Finset.sum_le_sum fun w hw => ?_
        have w934459 := Real.log_natCast_nonneg (Ideal.absNorm w.maximalIdeal.asIdeal)
        cases h : (w084172 w)[s]? with
        | none => simp [w128421, hw, h, w403562, w916375]
        | some β =>
          simp only [w128421, if_pos hw, h, w403562, w916375, Option.map_some, Option.getD_some, Option.elim_some]
          split_ifs <;> linarith
      · refine Function.support_subset_iff'.2 fun w hT => ?_
        simp only [w128421, if_neg (show w ∉ T from hT)]
        simp only [w403562, w916375, Option.elim_none, map_one, Real.log_one, ne_eq, not_true_eq_false, exists_const,
          if_false, sub_zero]
  have e1 : ∑ s ∈ Finset.range N, ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (((w829584 v)[s]?).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 =
      ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((w829584 v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum, w867066.w525857 _ _ (w364312 v).1]
  have e2 : ∑ s ∈ Finset.range N, ∑ w ∈ T,
        ((((w084172 w)[s]?).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 -
          (((w084172 w)[s]?).map fun _ => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)).getD 0) =
      ∑ w ∈ T, (((w084172 w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (w084172 w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_sub_distrib, w867066.w525857 _ _ (w836084 w).1,
      w867066.w525857 _ _ (w836084 w).1]
    simp
  have w633891 : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((w829584 v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum +
      ∑ w ∈ T, (((w084172 w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (w084172 w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ ∑ s ∈ Finset.range N, fs s := by
    rw [← e1, ← e2, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ => hs s
  have w098827 : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
    rw [← hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((w829584 v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + d * Real.log (w989147 * w654770) := by
    rw [← w098827, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (w364312 v).2 (Nat.cast_nonneg _)
  have hF : ∑ w ∈ T, (Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) -
        N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
      ∑ w ∈ T, (((w084172 w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (w084172 w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) +
      ∑ w ∈ T, -Real.log (w (R : F)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h1 := (w836084 w).2
    have h2 : ((w084172 w).length : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
        N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (w836084 w).1) (Real.log_natCast_nonneg _)
    linarith
  have w744013 := w867066.w366439 hR T
  rw [hd] at w744013
  have hc0 : 0 ≤ Real.log (w989147 * w654770) + Real.log R := by
    have h1 : (1 : ℝ) ≤ w989147 := by exact_mod_cast (show 1 ≤ w989147 by omega)
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h1 w717718)
    linarith [Real.log_natCast_nonneg R]
  have w831488 := w473788.w466381 F
  have hlast : (d : ℝ) * (Real.log (w989147 * w654770) + Real.log R) ≤
      d * (Real.log (w989147 * w654770) + Real.log R) * (1 + Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg d) hc0) w831488
  rw [ht]
  nlinarith [hI, hF, w633891, w744013, hlast]

end w387988.w430892
