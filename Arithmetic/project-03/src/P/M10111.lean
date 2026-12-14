import P.M57609

open w357961 w357961.w322504 w357961.v747052
open w357961.w560388.w779380 (w646443 w420888 v834982)
open w357961.w560388.w846893 (v174850 v973332 v129527 w935783 w502878)

noncomputable section
namespace w439130.w873140.w679651

section Grading
variable {K : Type} [Field K] {M : w322504.{0} K} {κ : Type} (G : w420888 M κ)

theorem w612514 : G.v780494 ∅ = 0 := by simp [w420888.v780494]

open Classical in
theorem w552904 (s : Set κ) (t : κ) :
    G.v780494 s * G.π t = if t ∈ s then G.π t else 0 := by
  rw [← G.w861796 t, G.w051792]
  split_ifs with h
  · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]
  · rw [Set.inter_singleton_eq_empty.2 h, w612514]

open Classical in
theorem w244565 (t' t : κ) : G.π t' * G.π t = if t' = t then G.π t else 0 := by
  split_ifs with h
  · rw [h, G.idem]
  · exact G.w775305 _ _ h

theorem w424715 : ∑ u ∈ G.π.support, G.π u = 1 := G.total

theorem w929740 (s : Finset κ) : G.v780494 ↑s = ∑ u ∈ s, G.π u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w612514]
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, G.w513361 (by simpa using ha), G.w861796, ih,
      Finset.sum_insert ha]

theorem w599500 (x y : M.tov747052.w775052) (t t'' : κ) : G.π t'' * (x * y) * G.π t =
    ∑ u ∈ G.π.support, G.π t'' * x * G.π u * (G.π u * y * G.π t) := by
  calc G.π t'' * (x * y) * G.π t = G.π t'' * (x * (∑ u ∈ G.π.support, G.π u) * y) * G.π t := by
        rw [w424715, mul_one]
    _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        calc G.π t'' * (x * G.π u * y) * G.π t = G.π t'' * x * (G.π u * G.π u) * y * G.π t := by
              rw [G.idem]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]

theorem w523729 {x : M.tov747052.w775052} {t : κ} (h : ∀ t', G.π t' * x * G.π t = 0) :
    x * G.π t = 0 := by
  calc x * G.π t = (∑ u ∈ G.π.support, G.π u) * x * G.π t := by rw [w424715, one_mul]
    _ = 0 := by rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_eq_zero fun u _ => h u

theorem w045669 {x : M.tov747052.w775052} (h : ∀ t t', G.π t' * x * G.π t = 0) :
    x = 0 := by
  calc x = x * ∑ u ∈ G.π.support, G.π u := by rw [w424715, mul_one]
    _ = 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun u _ => w523729 G (h u)

theorem w648153 {s : Set κ} {x : Unit → M.tov747052.W} :
    x ∈ (G.v121055 s).1 ↔ ∀ i, (G.v780494 s).1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  have e := congrArg (fun f : M.tov747052.w775052 => f.1 (y i)) (G.w051792 s s)
  simpa [Set.inter_self] using e

def v981940 [Add κ] (f : M.tov747052.w775052) (δ : κ) : Prop := ∀ t, f * G.π t = G.π (t + δ) * f

theorem w698244 [Add κ] {f : M.tov747052.w775052} {δ : κ} (hf : v981940 G f δ)
    (s : Set κ) : G.v780494 s * f = f * G.v780494 {t | t + δ ∈ s} := by
  classical
  calc G.v780494 s * f = ∑ u ∈ G.π.support, G.v780494 s * (f * G.π u) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, w424715, mul_one]
    _ = ∑ u ∈ G.π.support, f * (if u + δ ∈ s then G.π u else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hf u, ← mul_assoc, w552904]
        split_ifs
        · exact (hf u).symm
        · simp
    _ = f * G.v780494 {t | t + δ ∈ s} := by
        rw [← Finset.mul_sum]; simp [w420888.v780494, Finsupp.sum]

theorem w622946 [Add κ] {f : M.tov747052.w775052} {δ : κ} (hf : v981940 G f δ)
    {s : Set κ} (hs : ∀ t, t + δ ∈ s ↔ t ∈ s) : Commute f (G.v780494 s) := by
  rw [Commute, SemiconjBy, w698244 G hf, show {t | t + δ ∈ s} = s from Set.ext hs]

theorem v981940.mul [AddSemigroup κ] {f g : M.tov747052.w775052} {δ δ' : κ} (hf : v981940 G f δ)
    (hg : v981940 G g δ') : v981940 G (f * g) (δ' + δ) := fun t => by
  rw [mul_assoc, hg t, ← mul_assoc, hf, mul_assoc, add_assoc]

theorem v981940.pow [AddMonoid κ] {f : M.tov747052.w775052} {δ : κ} (hf : v981940 G f δ) (n : ℕ) :
    v981940 G (f ^ n) (n • δ) := by
  induction n with
  | zero => intro t; simp
  | succ n ih => rw [pow_succ, succ_nsmul']; exact ih.mul G hf

theorem w113229 {x : Unit → M.tov747052.W} : x ∈ (⊥ : M.Sub Unit).1 ↔ x = 0 := by
  rw [Sub.v254729, Submodule.mem_bot]

theorem w252280 (f g : M.tov747052.w775052) (w : M.tov747052.W) : (f * g).1 w = f.1 (g.1 w) := rfl
end Grading

section w020247
variable {K : Type} [Field K] {M : w322504.{0} K} {ι : Type} {dep : ι → ℕ} (G : w420888 M (v973332 dep → ℕ))
  {V : Type} [AddCommGroup V] [PartialOrder V] (wt : v973332 dep → V)

def w020247 (c c' : (v973332 dep → ℕ) → V) (F : AddMonoidAlgebra M.tov747052.w775052 (v174850 dep))
    (w : V) : Prop :=
  ∀ a t t', G.π t' * F.coeff a * G.π t ≠ 0 → c t + w ≤ Finsupp.weight wt a + c' t'

variable {G wt} {c c' c'' : (v973332 dep → ℕ) → V} {F F' : AddMonoidAlgebra M.tov747052.w775052 (v174850 dep)}
  {w w' : V}

theorem w020247.mono [IsOrderedAddMonoid V] (h : w020247 G wt c c' F w) (hw : w' ≤ w) :
    w020247 G wt c c' F w' :=
  fun a t t' w713276 => (add_le_add_right hw _).trans (h a t t' w713276)

theorem w365979 : w020247 G wt c c' 0 w := fun a t t' w713276 => by simp at w713276

theorem w020247.add (h : w020247 G wt c c' F w) (h' : w020247 G wt c c' F' w) :
    w020247 G wt c c' (F + F') w := by
  intro a t t' w713276
  by_contra hlt
  apply w713276
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, add_mul,
    not_ne_iff.1 (mt (h a t t') hlt), not_ne_iff.1 (mt (h' a t t') hlt), add_zero]

theorem w020247.v121055 (h : w020247 G wt c c' F w) (h' : w020247 G wt c c' F' w) :
    w020247 G wt c c' (F - F') w := by
  intro a t t' w713276
  by_contra hlt
  apply w713276
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, mul_sub, sub_mul,
    not_ne_iff.1 (mt (h a t t') hlt), not_ne_iff.1 (mt (h' a t t') hlt), sub_zero]

theorem w836729 {κ : Type} (s : Finset κ)
    {F : κ → AddMonoidAlgebra M.tov747052.w775052 (v174850 dep)} (h : ∀ k ∈ s, w020247 G wt c c' (F k) w) :
    w020247 G wt c c' (∑ k ∈ s, F k) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w365979 : w020247 G wt c c' 0 w)
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h k (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem w748963 {m : v174850 dep} {f : M.tov747052.w775052}
    (h : ∀ t t', G.π t' * f * G.π t ≠ 0 → c t + w ≤ Finsupp.weight wt m + c' t') :
    w020247 G wt c c' (AddMonoidAlgebra.single m f) w := by
  classical
  intro a t t' w713276
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at w713276
  split_ifs at w713276 with ha
  · subst ha; exact h t t' w713276
  · simp at w713276

theorem w020247.mul [IsOrderedAddMonoid V] (h' : w020247 G wt c' c'' F' w')
    (h : w020247 G wt c c' F w) : w020247 G wt c c'' (F' * F) (w + w') := by
  classical
  intro a t t'' w713276
  by_contra hlt
  apply w713276
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => ?_
  split_ifs with ha
  · rw [w599500]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_contra hu
    have h₁ := h' a₁ u t'' (left_ne_zero_of_mul hu)
    have h₂ := h a₂ t u (right_ne_zero_of_mul hu)
    apply hlt
    rw [← ha, map_add]
    calc c t + (w + w') = c t + w + w' := (add_assoc _ _ _).symm
      _ ≤ Finsupp.weight wt a₂ + c' u + w' := by gcongr
      _ = Finsupp.weight wt a₂ + (c' u + w') := add_assoc _ _ _
      _ ≤ Finsupp.weight wt a₂ + (Finsupp.weight wt a₁ + c'' t'') := by gcongr
      _ = Finsupp.weight wt a₁ + Finsupp.weight wt a₂ + c'' t'' := by abel
  · simp

theorem w368809 (hc : ∀ t, c t ≤ c' t) : w020247 G wt c c' 1 0 := by
  rw [AddMonoidAlgebra.one_def]
  refine w748963 fun t t' w713276 => ?_
  rw [mul_one, w244565] at w713276
  split_ifs at w713276 with ht
  · subst ht; simpa using hc t'
  · exact absurd rfl w713276

theorem w020247.pow [IsOrderedAddMonoid V] (h : w020247 G wt c c F w) (n : ℕ) :
    w020247 G wt c c (F ^ n) (n • w) := by
  induction n with
  | zero => simpa using (w368809 fun _ => le_rfl : w020247 G wt c c 1 0)
  | succ n ih => rw [pow_succ, succ_nsmul']; exact ih.mul h

theorem w020247.v481514 [IsOrderedAddMonoid V]
    {A B : AddMonoidAlgebra M.tov747052.w775052 (v174850 dep)} {x : V} (hA : w020247 G wt c c A x)
    (hB : w020247 G wt c c B x) (hAB : w020247 G wt c c (A - B) (x + x)) (v : ℕ) :
    w020247 G wt c c (A ^ v - B ^ v) ((v + 1) • x) := by
  induction v with
  | zero => rw [pow_zero, pow_zero, sub_self]; exact w365979
  | succ v ih =>
    have e : A ^ (v + 1) - B ^ (v + 1) = A * (A ^ v - B ^ v) + (A - B) * B ^ v := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [e]
    refine ((hA.mul ih).mono (le_of_eq ?_)).add (((hAB.mul (hB.pow v))).mono (le_of_eq ?_))
    · rw [succ_nsmul _ (v + 1)]
    · simp only [add_smul, one_smul, add_assoc]

theorem w232890 {f : M.tov747052.w775052} {δ : v973332 dep → ℕ} (hf : v981940 G f δ)
    (h : ∀ t, c t + w ≤ c' (t + δ)) : w020247 G wt c c' (AddMonoidAlgebra.single 0 f) w := by
  refine w748963 fun t t' w713276 => ?_
  rw [mul_assoc, hf t, ← mul_assoc, w244565] at w713276
  split_ifs at w713276 with ht
  · subst ht; simpa using h t
  · simp at w713276

theorem w256508 {s : Set (v973332 dep → ℕ)} (h : ∀ t ∈ s, c t + w ≤ c' t) :
    w020247 G wt c c' (AddMonoidAlgebra.single 0 (G.v780494 s)) w := by
  refine w748963 fun t t' w713276 => ?_
  rw [mul_assoc, w552904] at w713276
  split_ifs at w713276 with hs
  · rw [w244565] at w713276
    split_ifs at w713276 with ht
    · subst ht; simpa using h _ hs
    · simp at w713276
  · simp at w713276

theorem w633475 [IsOrderedAddMonoid V] (β : v973332 dep) :
    w020247 G wt c c (AddMonoidAlgebra.single (Finsupp.single β 1) 1) (wt β) := by
  refine w748963 fun t t' w713276 => ?_
  rw [mul_one, w244565] at w713276
  split_ifs at w713276 with ht
  · subst ht
    rw [Finsupp.weight_single, one_smul, add_comm]
  · simp at w713276

theorem w748089 [IsOrderedAddMonoid V] (hw : ∀ a : v174850 dep, 0 ≤ Finsupp.weight wt a)
    (hc : ∀ t, 0 ≤ c' t) (F : AddMonoidAlgebra M.tov747052.w775052 (v174850 dep)) :
    w020247 G wt (fun _ => 0) c' F 0 :=
  fun a _ t' _ => by simpa using add_nonneg (hw a) (hc t')
end w020247

section Weight
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {V : Type} [AddCommGroup V] (wt : v973332 dep → V)

def w281522 (S : Finset (v973332 dep)) (t : v973332 dep → ℕ) : V := ∑ β ∈ Sᶜ, t β • wt β

theorem w657731 (t : v973332 dep → ℕ) : w281522 wt Finset.univ t = 0 := by
  simp [w281522]

theorem w712302 {S : Finset (v973332 dep)} {β : v973332 dep} (hβ : β ∈ S) (n : ℕ)
    (t : v973332 dep → ℕ) : w281522 wt S (t + Pi.single β n) = w281522 wt S t := by
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have : γ ≠ β := fun e => (Finset.mem_compl.1 hγ) (e ▸ hβ)
  simp [this]

theorem w704673 {S : Finset (v973332 dep)} {β : v973332 dep} (hβ : β ∉ S)
    (t : v973332 dep → ℕ) : w281522 wt (insert β S) t = w281522 wt S t - t β • wt β := by
  rw [w281522, w281522, Finset.compl_insert, Finset.sum_erase_eq_sub (Finset.mem_compl.2 hβ)]

theorem w525930 {S : Finset (v973332 dep)} (s : v174850 dep)
    (hs : ∀ γ ∈ s.support, γ ∉ S) (t : v973332 dep → ℕ) :
    w281522 wt S (t + s) = w281522 wt S t + Finsupp.weight wt s := by
  rw [Finsupp.weight_eq_sum, w281522, w281522]
  rw [← Finset.sum_subset (Finset.subset_univ Sᶜ) fun γ _ hγ => ?_]
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ => by simp [add_smul]
  · have : γ ∉ s.support := fun h => hs γ h (by simpa using hγ)
    simp [Finsupp.notMem_support_iff.1 this]
end Weight

end w439130.w873140.w679651
