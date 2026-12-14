module
public import P.M00352
public import P.M88450
public import P.M90780
public import P.M44348
public import P.M25607
public import P.M47808

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416 w439130.v587466

abbrev w943419 (g : ℕ) := FractionRing (w034115 g)

abbrev w231567 (g : ℕ) : Algebra (w943419 g) (w660187 g) := (w415910 g).toAlgebra

abbrev w702367 (g : ℕ) : Module (w943419 g) (w660187 g) := (w231567 g).toModule

abbrev w240223 (g : ℕ) : SMul (w943419 g) (w660187 g) := (w231567 g).toSMul

attribute [local instance 2000] w231567 w702367 w240223

theorem w527261 (z : w943419 g) (x : w660187 g) : z • x = w415910 g z * x := rfl

theorem w613031.w375781 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)]
    (T : w613031 g M c B) (b : B) : algebraMap B (w660187 g) b ∈ w070333 g := by
  obtain ⟨z, hz⟩ := T.mem_range b
  exact ⟨z, hz⟩

def w748177 (M m : ℕ) : Set (w660187 g) :=
  Set.range fun β : Fin m → w935068 g M => ∏ j, w907575 M (β j)

abbrev w523061 (M m : ℕ) : Submodule (w943419 g) (w660187 g) :=
  Submodule.span (w943419 g) (w748177 (g := g) M m)

theorem w076515 {M n : ℕ} {r z : w660187 g} (hr : r ∈ w070333 g)
    (hz : z ∈ w523061 (g := g) M n) : r * z ∈ w523061 (g := g) M n := by
  obtain ⟨w, rfl⟩ := hr
  exact Submodule.smul_mem _ w hz

theorem w613031.w513913 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)]
    (T : w613031 g M c B) {m : ℕ} {x : w660187 g} (hx : x ∈ w189907 B (w907575 (g := g) M) m) :
    x ∈ w523061 (g := g) M m := by
  have hmul : ∀ (a : w935068 g M) (n : ℕ) (z : w660187 g), z ∈ w523061 (g := g) M n →
      w907575 M a * z ∈ w523061 (g := g) M (n + 1) := by
    intro a n z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨β, rfl⟩ := hw
      exact Submodule.subset_span ⟨Fin.cons a β, by simp [Fin.prod_univ_succ]⟩
    | zero => simp
    | add u v _ _ hu w573381 => rw [mul_add]; exact add_mem hu w573381
    | smul r u _ hu => rw [w527261, mul_left_comm]; exact w076515 ⟨r, rfl⟩ hu
  unfold w189907 at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    have h1 := w076515 (T.w375781 r)
      (Submodule.subset_span (⟨Fin.elim0, by simp⟩ : (1 : w660187 g) ∈ w748177 (g := g) M 0))
    rwa [mul_one] at h1
  | add u v i _ _ hu w573381 => exact add_mem hu w573381
  | mem_mul w hw i z _ hz =>
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨a, rfl⟩ := hw; exact hmul a i z hz
    | zero => simp
    | add u v _ _ hu w573381 => rw [add_mul]; exact add_mem hu w573381
    | smul r u _ hu =>
      rw [smul_mul_assoc, Algebra.smul_def]
      exact w076515 (T.w375781 r) hu

theorem w928275 {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {ι : Type} [Fintype ι]
    {v : ι → w660187 g} (w573381 : LinearIndependent (w943419 g) v)
    (hmem : ∀ i, v i ∈ w523061 (g := g) M m) : Fintype.card ι ≤ (m * M ^ 2) ^ g := by
  classical
  obtain ⟨b, w418262, w477261, hb⟩ := exists_linearIndependent (w943419 g) (w748177 (g := g) M m)
  have key : ∀ t : Finset (w660187 g), (t : Set (w660187 g)) ⊆ b → t.card ≤ (m * M ^ 2) ^ g := by
    intro t ht
    by_contra hlt
    choose β hβ using fun z : t => w418262 (ht z.2)
    obtain ⟨q, hq, hrel⟩ := w203642 hM hm (by rw [Fintype.card_coe]; omega) β
    have w576019 : ∑ z : t, algebraMap (w034115 g) (w943419 g) (q z) • (z : w660187 g) = 0 := by
      have h := congrArg (algebraMap (w722280 g) (w660187 g)) hrel
      simp only [map_sum, map_mul, map_prod, map_zero, w210356] at h
      rw [← h]
      exact Finset.sum_congr rfl fun z _ => by rw [w527261, w968956, ← hβ z]; rfl
    have h0 := Fintype.linearIndependent_iff.1 (hb.comp (fun z : t => (⟨(z : w660187 g), ht z.2⟩ : b))
      fun z z' h => Subtype.ext (congrArg Subtype.val h :)) _ w576019
    exact hq (funext fun z => IsFractionRing.injective (w034115 g) (w943419 g) ((h0 z).trans (map_zero _).symm))
  have hfin : b.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((m * M ^ 2) ^ g + 1)
    have := key t ht
    omega
  have := hfin.fintype
  have h := linearIndependent_le_span' v w573381 b (by rintro _ ⟨i, rfl⟩; rw [w477261]; exact hmem i)
  rw [Cardinal.mk_fintype, Nat.cast_le] at h
  exact h.trans (by simpa [Set.toFinset_card] using key b.toFinset (by simp))

theorem w331416 {M m : ℕ} {x : w660187 g} (hx : x ∈ w523061 (g := g) M m) :
    ∃ q : w034115 g, q ≠ 0 ∧ ∃ F : w722280 g, w384540 m F ∧
      algebraMap (w722280 g) (w660187 g) F = w837711 g q * x := by
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨β, rfl⟩ := hw
    refine ⟨1, one_ne_zero, ∏ j, w456002 M (β j), ?_, by rw [map_one, one_mul, map_prod]; rfl⟩
    simpa using w763650 Finset.univ _ fun j => w534172 M (β j)
  | zero => exact ⟨1, one_ne_zero, 0, w302920 m, by simp⟩
  | add u v _ _ hu w573381 =>
    obtain ⟨q, hq, F, hF, w594631⟩ := hu
    obtain ⟨q', hq', F', hF', w599514⟩ := w573381
    refine ⟨q * q', mul_ne_zero hq hq', w874333 g q' * F + w874333 g q * F', ?_, ?_⟩
    · simpa using ((w539512 q').mul hF).add ((w539512 q).mul hF')
    · rw [map_add, map_mul, map_mul, w594631, w599514, w210356, w210356, map_mul]
      ring
  | smul r u _ hu =>
    obtain ⟨q, hq, F, hF, w594631⟩ := hu
    obtain ⟨a, b, hb, hab⟩ := w698646 (g := g) ⟨r, rfl⟩
    refine ⟨b * q, mul_ne_zero hb hq, w874333 g a * F, by simpa using (w539512 a).mul hF, ?_⟩
    rw [map_mul, w594631, w210356, w527261, ← hab, map_mul]
    ring

section w647378

variable {M c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)]
  (P : w126505 B (w935068 g M) g (w907575 (g := g) M))
  (hd : ∀ j f, P.deriv j f = w895158 j f) (hcov : P.w526046 = w024281 M)
  (hvol : P.volume = w375369 g c)

include hcov hvol in
theorem w814404 (E : Fin g → w935068 g M) (i j : Fin g) :
    P.w810337 E i j ∈ w070333 g := by
  rw [w126505.w810337, hvol, hcov]
  refine mul_mem (mul_mem (natCast_mem _ c) (w403447 _)) (w752727 _ _ fun k l => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  · exact w403447 _

include hd in
theorem w082128 (E : Fin g → w935068 g M) (i : Fin g) (x : w660187 g) :
    P.field E i x = ∑ j, P.w810337 E i j * w895158 j x := by
  simp [w126505.field, hd]

include hd hcov hvol in
theorem w023948 (E : Fin g → w935068 g M) (i : Fin g) {x : w660187 g}
    (hx : x ∈ w002207 g) : P.field E i x ∈ w002207 g := by
  rw [w082128 P hd]
  exact sum_mem fun j _ => mul_mem (w694713 (w814404 P hcov hvol E i j)).1
    (w937747 j hx)

include hd in
theorem w424737 (E : Fin g → w935068 g M) (i : Fin g) {r : w660187 g} (hr : r ∈ w070333 g)
    (x : w660187 g) : P.field E i (r * x) = r * P.field E i x := by
  obtain ⟨z, rfl⟩ := hr
  have h0 : P.field E i (w415910 g z) = 0 := by simp [w082128 P hd, w601364]
  rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]

include hd in
theorem w971168 (E : Fin g → w935068 g M) (j : Fin g) (x : w660187 g) :
    algebraMap B (w660187 g) (P.minor E) * w895158 j x = ∑ i, P.w526046 (E i) j * P.field E i x := by
  set A := Matrix.of fun i j => P.w526046 (E i) j with hA
  have key : ∀ k, ∑ i, P.w526046 (E i) j * P.w810337 E i k =
      P.volume * A.det * (1 : Matrix (Fin g) (Fin g) (w660187 g)) k j := by
    intro k
    have h := congrFun (congrFun (Matrix.adjugate_mul A) k) j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [mul_assoc, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w126505.w810337, Matrix.adjugate_apply, hA, Matrix.of_apply]
    ring
  simp_rw [w082128 P hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, key, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, P.w171474]
  rfl

def w254383 (E : Fin g → w935068 g M) (l : List (Fin g)) (x : w660187 g) : w660187 g :=
  l.foldr (fun i h => P.field E i h) x

theorem w098967 (E : Fin g → w935068 g M) (l : List (Fin g)) (i : Fin g)
    (x : w660187 g) : w254383 P E (l ++ [i]) x = w254383 P E l (P.field E i x) := by
  simp [w254383, List.foldr_append]

theorem w812415 (E : Fin g → w935068 g M) (l : List (Fin g)) {ι : Type} (s : Finset ι)
    (f : ι → w660187 g) : w254383 P E l (∑ k ∈ s, f k) = ∑ k ∈ s, w254383 P E l (f k) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg (P.field E i) ih).trans (map_sum _ _ _)

include hd in
theorem w008282 (E : Fin g → w935068 g M) (l : List (Fin g)) {r : w660187 g}
    (hr : r ∈ w070333 g) (x : w660187 g) : w254383 P E l (r * x) = r * w254383 P E l x := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg (P.field E i) ih).trans (w424737 P hd E i hr _)

include hd hcov hvol in
theorem w577055 (E : Fin g → w935068 g M) (l : List (Fin g)) {x : w660187 g}
    (hx : x ∈ w002207 g) : w254383 P E l x ∈ w002207 g := by
  induction l with
  | nil => exact hx
  | cons i l ih => exact w023948 P hd hcov hvol E i ih

include hd hcov hvol in
theorem w425675 {E : Fin g → w935068 g M} (hμ : algebraMap B (w660187 g) (P.minor E) ≠ 0)
    (w698745 : algebraMap B (w660187 g) (P.minor E) ∈ w070333 g) {h : w660187 g} (hh : h ∈ w002207 g)
    (hV : ∀ l, w425899 (w254383 P E l h) = 0) (l : List (Fin g)) :
    w221145 l h ∈ w002207 g ∧ ∀ l', w425899 (w254383 P E l' (w221145 l h)) = 0 := by
  induction l with
  | nil => exact ⟨hh, hV⟩
  | cons j l ih =>
    obtain ⟨hz, hW⟩ := ih
    refine ⟨w937747 j hz, fun l' => ?_⟩
    set μ := algebraMap B (w660187 g) (P.minor E)
    have w639332 : ∀ i, μ⁻¹ * P.w526046 (E i) j ∈ w070333 g := fun i =>
      mul_mem (inv_mem w698745) (by rw [hcov]; exact w403447 _)
    have hmem : ∀ i, w254383 P E l' (P.field E i (w221145 l h)) ∈ w002207 g := fun i =>
      w577055 P hd hcov hvol E l' (w023948 P hd hcov hvol E i hz)
    have w354342 : w895158 j (w221145 l h) = ∑ i, (μ⁻¹ * P.w526046 (E i) j) * P.field E i (w221145 l h) := by
      rw [← inv_mul_cancel_left₀ hμ (w895158 j _), w971168 P hd, Finset.mul_sum]
      simp_rw [mul_assoc]
    show w425899 (w254383 P E l' (w895158 j (w221145 l h))) = 0
    rw [w354342, w812415, Finset.sum_congr rfl fun i _ => w008282 P hd E l' (w639332 i) _,
      w697065 _ _ fun i _ => mul_mem (w694713 (w639332 i)).1 (hmem i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [w371793 (w694713 (w639332 i)).1 (hmem i), ← w098967, hW,
      mul_zero]

theorem w610529 (E : Fin g → w935068 g M) (c₀ : w935068 g M) {m : ℕ}
    {s : w660187 g} (hs : s ∈ w189907 B (w907575 (g := g) M) m) (l : List (Fin g)) :
    w907575 M c₀ ^ (m + 2 * l.length) * w254383 P E l (s / w907575 M c₀ ^ m) ∈
      w189907 B (w907575 (g := g) M) (m + 2 * l.length) := by
  have hy := w558969 (g := g) M
  induction l with
  | nil =>
    show w907575 M c₀ ^ (m + 2 * 0) * (s / w907575 M c₀ ^ m) ∈ _
    rwa [mul_zero, add_zero, mul_div_cancel₀ s (pow_ne_zero _ (hy c₀))]
  | cons i l ih =>
    have h1 := P.w772129 hy E i c₀ ih
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (hy c₀))] at h1
    rwa [List.length_cons, show m + 2 * (l.length + 1) = m + 2 * l.length + 2 by ring]

include hd hcov hvol in
theorem w932708 {E : Fin g → w935068 g M}
    (hμ : algebraMap B (w660187 g) (P.minor E) ≠ 0) (w698745 : algebraMap B (w660187 g) (P.minor E) ∈ w070333 g)
    {c₀ : w935068 g M} (hc₀ : w252331 M c₀ ≠ 0) {m : ℕ} {s : w660187 g} (hs : s ∈ w523061 (g := g) M m)
    (h : ∀ l, w425899 (w907575 M c₀ ^ (m + 2 * l.length) *
      w254383 P E l (s / w907575 M c₀ ^ m)) = 0) : s = 0 := by
  obtain ⟨q, hq, F, hF, hFs⟩ := w331416 hs
  set y₀ := w907575 (g := g) M c₀ with hy₀
  have w969678 : y₀ ∈ w002207 g := w789897 _
  have w953153 : y₀⁻¹ ∈ w002207 g := ⟨1, w456002 M c₀, by rwa [w591080],
    by rw [map_one]; exact inv_mul_cancel₀ (w558969 M c₀)⟩
  have hfz : s / y₀ ^ m ∈ w002207 g := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_mem ⟨F, w874333 g q, by rwa [w423192], by rw [w210356, hFs, mul_comm]⟩
      (pow_mem w953153 m)
  have hV : ∀ l, w425899 (w254383 P E l (s / y₀ ^ m)) = 0 := fun l => by
    have h1 := h l
    rw [w371793 (pow_mem w969678 _) (w577055 P hd hcov hvol E l hfz), hy₀, w907575,
      ← map_pow, w582256, map_pow, w591080] at h1
    exact (mul_eq_zero.1 h1).resolve_left (w961563 (pow_ne_zero _ hc₀))
  have e : algebraMap (w722280 g) (w660187 g) F = (w837711 g q * y₀ ^ m) * (s / y₀ ^ m) := by
    rw [hFs, mul_assoc, mul_div_cancel₀ s (pow_ne_zero _ (w558969 M c₀))]
  have hqz : w837711 g q ∈ w002207 g := w789897 (w874333 g q)
  have hF0 : F = 0 := w139729 hF fun l => by
    have h2 := w019685 (mul_mem hqz (pow_mem w969678 m)) hfz
      (fun l => (w425675 P hd hcov hvol hμ w698745 hfz hV l).2 []) l
    rw [← e, w637018, w582256] at h2
    exact w116852 (h2.trans (map_zero _).symm)
  rw [hF0, map_zero] at hFs
  exact (mul_eq_zero.1 hFs.symm).resolve_left (w961563 hq)

end w647378

section Bound

variable {M c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)]

def w613031.w684270 (T : w613031 g M c B) : Subalgebra B (w660187 g) where
  carrier := {x | x ∈ w002207 g ∧ w425899 x ∈ Set.range (algebraMap B (w660187 g))}
  mul_mem' := by
    rintro x x' ⟨hx, b, hb⟩ ⟨hx', b', hb'⟩
    exact ⟨mul_mem hx hx', b * b', by rw [w371793 hx hx', map_mul, hb, hb']⟩
  add_mem' := by
    rintro x x' ⟨hx, b, hb⟩ ⟨hx', b', hb'⟩
    exact ⟨add_mem hx hx', b + b', by rw [w160719 hx hx', map_add, hb, hb']⟩
  algebraMap_mem' b := by
    obtain ⟨h1, h2⟩ := w694713 (T.w375781 b)
    exact ⟨h1, b, h2.symm⟩

theorem w613031.w865907 (T : w613031 g M c B) (n : ℕ) :
    w189907 B (w907575 (g := g) M) n ≤ Subalgebra.toSubmodule T.w684270 := by
  have hy : ∀ a, w907575 (g := g) M a ∈ T.w684270 := fun a =>
    ⟨w789897 _, T.null a, by
      rw [w907575, w582256, w591080, T.w332612]⟩
  induction n with
  | zero => rw [w189907, pow_zero, Submodule.one_le]; exact T.w684270.one_mem
  | succ n ih =>
    rw [w189907, pow_succ', Submodule.mul_le]
    exact fun u hu v w573381 => T.w684270.mul_mem
      ((Submodule.span_le (p := Subalgebra.toSubmodule T.w684270)).2 (Set.range_subset_iff.2 hy) hu) (ih w573381)

theorem w613031.w941678 (hM : 0 < M) (h2 : 2 ∣ M) (T : w613031 g M c B) {m : ℕ}
    {ι : Type} [Fintype ι] {v : ι → w660187 g} (w573381 : LinearIndependent B v)
    (hmem : ∀ i, v i ∈ w189907 B (w907575 (g := g) M) m) : LinearIndependent (w943419 g) v := by
  classical
  have : IsDomain B := T.injective.isDomain
  obtain ⟨P, hd, hcov, hvol, w159613⟩ := T.w917917 hM h2
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, T.null c₀ ≠ 0 := by
    by_contra hn
    push Not at hn
    have h1 := T.w741979 (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
    exact bot_ne_top ((Ideal.span_eq_bot.2 (by rintro _ ⟨a, -, rfl⟩; exact hn a)).symm.trans h1)
  obtain ⟨E, hE⟩ : ∃ E, T.minor E ≠ 0 := by
    by_contra hn
    push Not at hn
    exact bot_ne_top ((Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact hn E)).symm.trans T.w161953)
  have hθ : w252331 M c₀ ≠ 0 := fun h0 => hc₀ (T.injective (by rw [T.w332612, h0, map_zero, map_zero]))
  have hμ : algebraMap B (w660187 g) (P.minor E) ≠ 0 := by
    rw [w159613]
    exact fun h0 => hE (T.injective (h0.trans (map_zero _).symm))
  set y₀ := w907575 (g := g) M c₀
  have w107972 : ∀ l i, y₀ ^ (m + 2 * l.length) * w254383 P E l (v i / y₀ ^ m) ∈ T.w684270 :=
    fun l i => T.w865907 _ (w610529 P E c₀ (hmem i) l)
  have w745081 : ∀ z : ι → w660187 g, (∀ i, z i ∈ w070333 g) → ∀ l,
      w425899 (y₀ ^ (m + 2 * l.length) * w254383 P E l ((∑ i, z i * v i) / y₀ ^ m)) =
        ∑ i, z i * w425899 (y₀ ^ (m + 2 * l.length) * w254383 P E l (v i / y₀ ^ m)) := by
    intro z hz l
    have hz' := fun i => w694713 (hz i)
    rw [Finset.sum_div, w812415, Finset.mul_sum, Finset.sum_congr rfl fun i _ => by
      rw [mul_div_assoc, w008282 P hd E l (hz i), mul_left_comm],
      w697065 _ _ fun i _ => mul_mem (hz' i).1 (w107972 l i).1]
    exact Finset.sum_congr rfl fun i _ => by rw [w371793 (hz' i).1 (w107972 l i).1, (hz' i).2]
  choose w hw using fun (l : List (Fin g)) (i : ι) => (w107972 l i).2
  rw [Fintype.linearIndependent_iff]
  intro a ha i₀
  by_contra hi₀
  obtain ⟨b, ⟨i₁, -, hb⟩, w170880⟩ := w588521 T.injective Finset.univ (fun i l => w l i)
    (fun i => w415910 g (a i)) ⟨i₀, Finset.mem_univ _, (map_ne_zero _).2 hi₀⟩ fun l => by
      simp_rw [hw]
      rw [← w745081 _ (fun i => ⟨a i, rfl⟩) l, show ∑ i, w415910 g (a i) * v i = 0 from ha, zero_div,
        show w254383 P E l 0 = 0 by simpa using w812415 P E l (∅ : Finset (Fin 1)) fun _ => 0, mul_zero]
      simpa using w582256 (g := g) 0
  refine hb (Fintype.linearIndependent_iff.1 w573381 b ?_ i₁)
  simp only [Algebra.smul_def]
  refine w932708 P hd hcov hvol hμ (T.w375781 _) hθ
    (sum_mem fun i _ => w076515 (T.w375781 _) (T.w513913 (hmem i)))
    fun l => ?_
  rw [w745081 _ (fun i => T.w375781 _) l]
  simp_rw [← hw, ← map_mul, ← map_sum]
  rw [w170880 l, map_zero]

end Bound

theorem w613031.w126316 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : w613031 g M c B) {m : ℕ} (hm : 0 < m) :
    Module.rank B (w189907 B (w907575 (g := g) M) m) ≤ ((m * M ^ 2) ^ g : ℕ) := by
  have : Nontrivial B := ⟨⟨0, 1, fun h => zero_ne_one
    ((map_zero (algebraMap B (w660187 g))).symm.trans ((congrArg _ h).trans (map_one _)))⟩⟩
  refine rank_le fun s hs => ?_
  have h := w928275 hM hm (T.w941678 hM h2
    (hs.map' (w189907 B (w907575 (g := g) M) m).subtype (Submodule.ker_subtype _)) fun i => i.1.2)
    fun i => T.w513913 i.1.2
  rwa [Fintype.card_coe] at h

end w439130.w611278
