module
public import P.M05811

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial w548559 w357961.w560388.w846893 w439130.w966260.v052606 w439130.w966260.w738162 w439130.V.w618655
open w439130.w966260.v542217 (w007973 w092630)
open w439130.w966260.Core (w647678)
open Fintype (card)
open w439130.V.v817492.w579700

section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def w293480 {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : v129527 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1) :
    v129527 K fun _ : v696134 ι r' r => m + 1 :=
  C c * X ⟨(.inr none, 0), Nat.succ_pos m⟩ ^ a *
    (∏ j, X ⟨(.inr (some j), 0), Nat.succ_pos m⟩ ^ b j) *
    rename (fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩) R₀

private lemma w382667 {ι : Type} {K : Type} [Field K] (v : v973332 fun _ : ι => m + 1)
    (w573381 : v.1.2 = 0) (a : ℕ) :
    (X v : v129527 K fun _ : ι => m + 1) ^ a ∈ w271546 p _ K 1 ((a : ℝ) / (p : ℝ) ^ m) := by
  rw [w606670]
  intro s hs
  rw [X_pow_eq_monomial] at hs
  have hs' := support_monomial_subset hs
  rw [Finset.mem_singleton] at hs'
  subst hs'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  change (Finsupp.weight fun w : v973332 (fun _ : ι => m + 1) => (1 : ι → ℝ) w.1.1 * w269440 p w)
    (Finsupp.single v a) ≤ _
  erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp only [w269440, w573381, Pi.one_apply, one_mul, zero_add, pow_one, nsmul_eq_mul]
  exact le_of_eq (by field_simp; ring)

private lemma w723030 {ι κ : Type} {K : Type} [Field K] (v : κ → v973332 fun _ : ι => m + 1)
    (w573381 : ∀ j, (v j).1.2 = 0) (b : κ → ℕ) (s : Finset κ) :
    (∏ j ∈ s, (X (v j) : v129527 K fun _ : ι => m + 1) ^ b j) ∈
      w271546 p _ K 1 (((∑ j ∈ s, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [w606670]
    intro a ha
    simp only [Finset.prod_empty] at ha
    rw [show (1 : v129527 K fun _ : ι => m + 1) = monomial 0 1 from rfl] at ha
    have := support_monomial_subset ha
    rw [Finset.mem_singleton] at this
    subst this
    simp [v957260]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have := w294710 (w382667 (p := p) (K := K) (v j) (w573381 j) (b j)) ih
    have key : ((b j + ∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m =
        (b j : ℝ) / (p : ℝ) ^ m + ((∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m := by
      push_cast
      ring
    rw [key]
    exact this

private lemma w700581 {ι ζ : Type} {K : Type} [Field K] (g : ι → ζ) (hg : Function.Injective g)
    {γ : ℝ} {R : v129527 K fun _ : ι => m + 1} (hR : R ∈ w271546 p _ K 1 γ) :
    (rename (fun v : v973332 (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      v973332 fun _ : ζ => m + 1)) R : v129527 K fun _ : ζ => m + 1) ∈ w271546 p (fun _ : ζ => m + 1) K 1 γ := by
  classical
  have hR' := w606670.1 hR
  refine w606670.2 ?_
  have hinj : Function.Injective (fun v : v973332 (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      v973332 fun _ : ζ => m + 1)) := by
    rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨b, j⟩, hb⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    rw [hg h1]
  intro a ha
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ((support_rename_of_injective hinj).le ha)
  refine le_of_eq_of_le ?_ (hR' a' ha')
  simp only [v957260]
  erw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  rfl

private lemma w801338 {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ)
    (b : Fin r → ℕ) (R₀ : v129527 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    {γ : ℝ} (hR : R₀ ∈ w271546 p _ K 1 γ) :
    w293480 (m := m) c a b R₀ ∈ w271546 p _ K 1 (γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  have hC : (C c : v129527 K fun _ : v696134 ι r' r => m + 1) ∈ w271546 p _ K 1 0 := by
    rw [w606670]
    intro s hs
    rw [C_apply] at hs
    have := support_monomial_subset hs
    rw [Finset.mem_singleton] at this
    subst this
    simp [v957260]
  have h1 := w294710 (w294710 (w294710 hC (w382667 (p := p) (K := K)
    (⟨(.inr none, 0), Nat.succ_pos m⟩ : v973332 fun _ : v696134 ι r' r => m + 1) rfl a))
    (w723030 (p := p) (K := K) (fun j => (⟨(.inr (some j), 0), Nat.succ_pos m⟩ :
      v973332 fun _ : v696134 ι r' r => m + 1)) (fun _ => rfl) b Finset.univ))
    (w700581 (p := p) (K := K) Sum.inl Sum.inl_injective hR)
  have key : γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m =
      0 + (a : ℝ) / (p : ℝ) ^ m + ((∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m + γ := by
    push_cast
    ring
  rw [key]
  exact h1

omit [Fact p.Prime] in
private lemma w810707 {ι : Type} {r' r : ℕ} {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : v129527 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    (z : w300491 p (v696134 ι r' r) S) :
    ev K _ z (w293480 (m := m) c a b R₀) = algebraMap K S c * (z (.inr none)).coeff 0 ^ a *
      (∏ j, (z (.inr (some j))).coeff 0 ^ b j) * ev K _ (fun v => z (.inl v)) R₀ := by
  unfold w293480
  rw [map_mul, map_mul, map_mul, map_pow, map_prod]
  congr 1
  · congr 1
    · congr 1
      · exact (ev K _ z).commutes c
      · congr 1
        exact w357961.w560388.w846893.w695311 z _
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow]
      congr 1
      exact w357961.w560388.w846893.w695311 z _
  · exact aeval_rename _ _ _

private lemma w460773 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ}
    {R : v129527 K dep} (h : R ∈ w271546 p dep K ω γ) (hγ : γ ≤ γ') : R ∈ w271546 p dep K ω γ' := by
  rw [w606670] at h ⊢
  exact fun a ha => (h a ha).trans hγ

private lemma w420659 {F : Type} [Field F] {w934137 b U E w555800 n1 w570428 w074350 X w047994 w260135 w645496 w829812 w271790 : F}
    (hR : U * (w271790 * w934137) = X * w829812) (hMp : w271790 * w645496 = E * w570428) (w192885 : E * w555800 = 1)
    (h12 : n1 * w570428 = w074350) (hP : w047994 * w260135 = w645496) (hβ : b * w074350 * U = X * w260135)
    (w713276 : U * E * w570428 * w260135 ≠ 0) : w934137 = b * (w555800 * n1 * w047994 * w829812) := by
  apply mul_left_cancel₀ w713276
  linear_combination (-(U * w260135 * w934137)) * hMp + (w260135 * w645496) * hR -
    (U * w570428 * n1 * w047994 * w260135 * b * w829812) * w192885 - (U * b * w829812 * w047994 * w260135) * h12 -
    (U * b * w829812 * w074350) * hP - (w645496 * w829812) * hβ

end Section

private lemma w269955 {ι F : Type} [Fintype ι] [Field F] (X E P : F) (f g : ι → F) :
    ∑ i, X * f i * (E * g i / P) = X * E / P * ∑ i, f i * g i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem w040565 : w255216 := by
  intro hInv hNO w075152 w491196 p _ m K Ω σ κ _ _ _ _ _ _ _ r' r D W l' ρ Q x A ν hQ hρ w083319 hx w721173 hν
    w477261 θ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨w307765, w999348, w656565, w869645⟩ := hQ
  have hpos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨w, hw, hP⟩ := w551340 x Q w307765
  have hT := w203243 hInv Q x A ν w hx hw w721173 w477261 hP
  set T := v957874 p m (w297750 x ν) (v804236 p m w (shift p m x Q)) with w954161
  obtain ⟨I, hI, w651298⟩ := T.support.exists_max_image
    (fun I => toLex (fun i => w731930 p I (finSumFinEquiv.symm i)))
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hT))
  have hbound : ∀ (U : Finset (Fin r' ⊕ Fin r)) (V : Finset (σ ⊕ Fin r)),
      (∀ l k, k ∈ U → w297750 x ν l k ≠ 0 → l ∈ V) →
      ∑ k ∈ U, w731930 p I k ≤ ∑ _l ∈ V, (D + 1) * p ^ m := by
    intro U V hUV
    obtain ⟨b, hb, hle⟩ := w085237 _ _ U V hUV I hI
    have hb' : b ∈ (shift p m x Q).support := by
      rw [MvPolynomial.mem_support_iff] at hb ⊢
      unfold v804236 at hb
      rw [coeff_weightedHomogeneousComponent] at hb
      split_ifs at hb with h
      · exact hb
      · exact absurd rfl hb
    obtain ⟨c, hc, hcle⟩ := w456869 x Q b hb'
    exact hle.trans (Finset.sum_le_sum fun l _ => (hcle l).trans (w999348 c hc l))
  have hper : ∀ k : Fin r, w731930 p I (.inr k) ≤ (D + 1) * p ^ m := by
    intro k
    have := hbound {.inr k} {.inr k} (by
      intro l k' hk' w713276
      simp only [Finset.mem_singleton] at hk' ⊢
      subst hk'
      by_contra hl
      exact w713276 (by simp [w297750, hl]))
    simpa using this
  have w446516 : ∑ i, w731930 p I i ≤ θ * p ^ m := by
    have := hbound Finset.univ Finset.univ (by simp)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    calc _ ≤ _ := this
      _ = θ * p ^ m := by simp only [θ]; ring
  have htan : ∀ i a, ∑ l, (w092630 p K x (pderiv l (ρ i))).coeff 0 *
      ((x l).coeff 0 * (ν (l, a)).coeff 0) = 0 := by
    intro i a
    rw [← hν i a]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [WittVector.mul_coeff_zero]
    ring
  have w179062 := hNO p m (l' + (r - 1) * (D + 1)) K Ω σ (Fin r) (Fin r') ρ Q x
    (fun l a => (x l).coeff 0 * (ν (l, a)).coeff 0) (fun k => (x (.inr k)).coeff 0) w w656565
    (fun i j _ => by rw [hρ i]) w083319 htan hw I hI
  have w800715 : ∀ j : Fin r, l' * p ^ m ≤ w731930 p I (.inr j) := by
    intro j
    have hsplit := Finset.add_sum_erase Finset.univ (fun k => w731930 p I (.inr k))
      (Finset.mem_univ j)
    have w220781 : ∑ k ∈ Finset.univ.erase j, w731930 p I (.inr k) ≤ (r - 1) * ((D + 1) * p ^ m) := by
      calc _ ≤ ∑ _k ∈ Finset.univ.erase j, (D + 1) * p ^ m := Finset.sum_le_sum fun k _ => hper k
        _ = _ := by simp [Finset.card_erase_of_mem]
    have h1 : (l' + (r - 1) * (D + 1)) * p ^ m = l' * p ^ m + (r - 1) * ((D + 1) * p ^ m) := by
      ring
    omega
  have w923469 : v957260 p 1 I ≤ θ := by
    rw [w579700.w723958, div_le_iff₀ hpos]
    exact_mod_cast w446516
  refine ⟨w995421 (p := p) (m := m) K σ r' r w Q I, w588669 D w Q w999348 I, ?_, ?_⟩
  · rw [w685875]
    exact MvPolynomial.mem_support_iff.1 hI
  intro e ε N e₀ w285781 he₀
  obtain ⟨R₀, hR₀, w888292⟩ := w491196 p m K (σ ⊕ Fin r) (Fin r' ⊕ Fin r) Q D
    (5 * W + D + 3 * ∑ l, (e l).natAbs) θ e ε N I (w869645 e ε N w285781) w923469
  refine ⟨w293480 (m := m) ((e₀ : K)⁻¹ ^ (∑ i, w731930 p I i)) (θ * p ^ m - ∑ a, w731930 p I (.inl a))
    (fun j => w731930 p I (.inr j) - l' * p ^ m) R₀, ?_, ?_⟩
  · refine w460773 (w801338 _ _ _ R₀ hR₀) ?_
    have hab : θ * p ^ m - ∑ a, w731930 p I (.inl a) + ∑ j, (w731930 p I (.inr j) - l' * p ^ m) ≤
        2 * θ * p ^ m := by
      have h1 : ∑ j, (w731930 p I (.inr j) - l' * p ^ m) ≤ ∑ j, w731930 p I (.inr j) :=
        Finset.sum_le_sum fun j _ => Nat.sub_le _ _
      have h2 : ∑ j : Fin r, w731930 p I (.inr j) ≤ ∑ i, w731930 p I i := by
        rw [Fintype.sum_sum_type]
        exact Nat.le_add_left _ _
      have h3 := Nat.sub_le (θ * p ^ m) (∑ a, w731930 p I (.inl a))
      have h4 : 2 * θ * p ^ m = θ * p ^ m + θ * p ^ m := by ring
      omega
    have w157548 : (((θ * p ^ m - ∑ a, w731930 p I (.inl a) +
        ∑ j, (w731930 p I (.inr j) - l' * p ^ m) : ℕ) : ℝ)) / (p : ℝ) ^ m ≤ 2 * θ := by
      rw [div_le_iff₀ hpos]
      exact_mod_cast (hab.trans_eq (by ring))
    push_cast at w157548 ⊢
    linarith
  intro Ω' _ _ _ _ u' t u β y π x' hu hπ ht hxu hy w057948 hβ
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap K Ω').injective p
  have hx' : ∀ l, (x' l).coeff 0 ≠ 0 := fun l => by
    simp only [x', w300491.map, WittVector.map_coeff]
    exact (map_ne_zero _).2 (hx l)
  have w800729 : shift p m x' Q = (shift p m x Q).map (algebraMap Ω Ω') := by
    have h := w353929 (m := m) (IsScalarTower.toAlgHom K Ω Ω') x Q
    rw [IsScalarTower.coe_toAlgHom] at h
    exact h.symm
  have hw' : w652623 p m w (shift p m x' Q) := w800729 ▸ w277115 _ hw
  have hwI := w682418 (p := p) (m := m) (w297750 x ν) w _ I hI
  have hR := w888292 Ω' x' u' t u y w hx' hu ht hxu hy hw' hwI
  have hE : ((e₀ : Ω')) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff Ω' p]
    exact he₀
  obtain ⟨hA1, hA2⟩ := w057948
  choose w469344 w040218 using hA1
  choose w723868 w176159 w391106 w473037 w995962 w390261 using hA2
  set E : Ω' := (e₀ : Ω') with w730890
  set π₀ : Option (Fin r) → Ω' := fun o => (π o).coeff 0 with hπ₀
  let M : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → Ω' := fun b a =>
    Sum.elim (fun b' => Sum.elim (fun a' => if b' = a' then E * π₀ none else 0)
        (fun j => E * w176159 j b' / π₀ (some j)) a)
      (fun i => Sum.elim (fun _ => 0) (fun j => E * w391106 j i / π₀ (some j)) a) b
  let w139207 : κ → Fin r' ⊕ Fin r → Ω' := fun k a =>
    Sum.elim (fun a' => E * w469344 a' k) (fun j => E * w723868 j k / π₀ (some j)) a
  have hcol : (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) = fun l a =>
      (∑ b, algebraMap Ω Ω' (w297750 x ν l b) * M b a) +
        ∑ k, algebraMap Ω Ω' ((x l).coeff 0 * A l k) * w139207 k a := by
    funext l a
    have w712842 : (x' l).coeff 0 = algebraMap Ω Ω' ((x l).coeff 0) := by
      simp [x', w300491.map, WittVector.map_coeff]
    rcases a with a | j
    · have h := w040218 a l
      simp only at h
      have hY : (y (some l, .inl a)).coeff 0 + ↑(e l) * (y (none, .inl a)).coeff 0 / u.coeff 0 =
          E * (π₀ none * algebraMap Ω Ω' ((ν (l, a)).coeff 0) +
            ∑ k, algebraMap Ω Ω' (A l k) * w469344 a k) := by
        rw [← h]
        field_simp
      rw [w712842, hY]
      simp only [Fintype.sum_sum_type, w297750, M, w139207, Sum.elim_inl, Sum.elim_inr, mul_zero,
        Finset.sum_const_zero, add_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        map_mul]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by ring
    · have h := w390261 j l
      simp only at h
      have w600265 : π₀ (some j) ≠ 0 := hπ (some j)
      have hY : (y (some l, .inr j)).coeff 0 + ↑(e l) * (y (none, .inr j)).coeff 0 / u.coeff 0 =
          E * (∑ k, algebraMap Ω Ω' (A l k) * w723868 j k +
            ∑ a, algebraMap Ω Ω' ((ν (l, a)).coeff 0) * w176159 j a +
            Sum.elim (fun _ => 0) (w391106 j) l) / π₀ (some j) := by
        rw [← h]
        field_simp
      rw [w712842, hY]
      rcases l with s | i0
      · simp [Fintype.sum_sum_type, w297750, M, w139207]
        simp only [w269955]
        ring
      · simp [Fintype.sum_sum_type, w297750, M, w139207]
        simp only [apply_ite (algebraMap Ω Ω'), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, w269955]
        ring
  have w745081 : v957874 p m (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) (v804236 p m w (shift p m x' Q)) =
      v957874 p m M (T.map (algebraMap Ω Ω')) := by
    rw [hcol, w800729, ← w966602,
      hInv p m K Ω (σ ⊕ Fin r) κ (Fin r' ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw w721173
        Ω' _ w139207, w954161, w049934, w168307]
  have hM : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → M i j = 0 := by
    rintro (i | i) (j | j) h <;>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
        Fin.val_castAdd, Fin.val_natAdd] at h
    · have hij : i ≠ j := fun hij => by subst hij; exact lt_irrefl _ h
      simp [M, hij]
    · exact absurd h (by have := i.isLt; omega)
    · simp [M]
    · simp [M, w995962 j i (by rw [Fin.lt_def]; omega)]
  have w631905 := w114568 w075152 (T.map (algebraMap Ω Ω')) I M
    (fun I' h => w651298 I' (MvPolynomial.support_map_subset _ _ h)) hM
  rw [w745081, w631905, MvPolynomial.coeff_map] at hR
  have w814361 := congrArg (fun z : WittVector p Ω' => z.coeff 0 ^ p ^ m) hβ
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow, map_prod] at w814361
  rw [w685875, w810707]
  simp only [WittVector.constantCoeff_apply, mul_pow, ← pow_mul] at w814361
  have w452736 : ∀ o, π₀ o ≠ 0 := hπ
  have w109850 : ∑ a, w731930 p I (.inl a) ≤ θ * p ^ m := by
    refine le_trans ?_ w446516
    rw [Fintype.sum_sum_type]
    exact Nat.le_add_right _ _
  have hMp : (∏ i, M i i ^ w731930 p I i) * ∏ j, π₀ (some j) ^ w731930 p I (.inr j) =
      E ^ (∑ i, w731930 p I i) * π₀ none ^ (∑ a, w731930 p I (.inl a)) := by
    rw [Fintype.prod_sum_type, Fintype.sum_sum_type, mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∀ a : Fin r', M (.inl a) (.inl a) = E * π₀ none := fun a => by simp [M]
    have h2 : ∀ j : Fin r, M (.inr j) (.inr j) ^ w731930 p I (.inr j) * π₀ (some j) ^ w731930 p I (.inr j) =
        E ^ w731930 p I (.inr j) := fun j => by
      rw [← mul_pow]
      congr 1
      simp only [M, Sum.elim_inr, w473037, mul_one]
      field_simp [w452736 (some j)]
    simp only [h1, h2, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  refine w420659 hR hMp (E := E ^ (∑ i, w731930 p I i)) ?_ (n1 := π₀ none ^ (θ * p ^ m -
    ∑ a, w731930 p I (.inl a))) (h12 := by rw [← pow_add, Nat.sub_add_cancel w109850]) ?_ w814361 ?_
  · rw [map_pow, map_inv₀, map_intCast, ← mul_pow, mul_inv_cancel₀ hE, one_pow]
  · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    change (π (some j)).coeff 0 ^ (w731930 p I (.inr j) - l' * p ^ m) *
      (π (some j)).coeff 0 ^ (l' * p ^ m) =
      (π (some j)).coeff 0 ^ w731930 p I (.inr j)
    rw [← pow_add, Nat.sub_add_cancel (w800715 j)]
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hE))
      (pow_ne_zero _ (w452736 none))) (pow_ne_zero _ ?_)
    exact Finset.prod_ne_zero_iff.2 fun j _ => w452736 (some j)


end w439130.V.v817492
