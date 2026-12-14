import P.M06306
import P.M81211

noncomputable section
namespace w403962.w926509
open w439130 w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {w103486 : ι' → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem w915279 (ω : ι → ℝ) (a : v174850 dep) :
    v957260 p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * w269440 p v) := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

omit [Fact p.Prime] in
theorem w949983 (c : ℝ) (ω : ι → ℝ) (a : v174850 dep) :
    v957260 p (fun l => c * ω l) a = c * v957260 p ω a := by
  rw [w915279, w915279, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem w437005 (ω : ι → ℝ) (x : K) : (C x : v129527 K dep) ∈ w548977 p dep K ω 0 := by
  classical
  refine w423200.2 fun b hb => ?_
  rw [mem_support_iff, coeff_C] at hb
  split_ifs at hb with h
  · subst h
    simp [v957260]
  · exact absurd rfl hb

theorem w636129 (ω : ι → ℝ) (a : v174850 dep) (x : K) :
    (monomial a x : v129527 K dep) ∈ w548977 p dep K ω (v957260 p ω a) :=
  w423200.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem w543040 {ω : ι → ℝ} {γ γ' : ℝ} {Q : v129527 K dep} (hQ : Q ∈ w548977 p dep K ω γ)
    (h : γ' ≤ γ) :
    Q ∈ w360719 p dep K ω γ' :=
  w910113.2 fun b hb => by rw [w423200.1 hQ b hb]; exact h

theorem w744031 {ω : ι → ℝ} {γ γ' : ℝ} {Q : v129527 K dep} (hQ : Q ∈ w548977 p dep K ω γ)
    (h : γ ≤ γ') :
    Q ∈ w271546 p dep K ω γ' :=
  w606670.2 fun b hb => by rw [w423200.1 hQ b hb]; exact h

theorem w282860 {ω : ι → ℝ} {γ γ' : ℝ} {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ w271546 p dep K ω γ' :=
  w606670.2 fun b hb => (w606670.1 hQ b hb).trans h

theorem w671124 {ω ω' : ι → ℝ} {γ : ℝ} {Q : v129527 K dep} (hω : ∀ l, ω' l ≤ ω l)
    (hQ : Q ∈ w271546 p dep K ω γ) : Q ∈ w271546 p dep K ω' γ :=
  w606670.2 fun b hb => (w946431 hω b).trans (w606670.1 hQ b hb)

theorem w351428 {β : Type} (s : Finset β) (f : β → v129527 K dep) (g : β → ℝ) {ω : ι → ℝ}
    (h : ∀ b ∈ s, f b ∈ w548977 p dep K ω (g b)) : ∏ b ∈ s, f b ∈ w548977 p dep K ω (∑ b ∈ s, g b) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (@fun b s hb ih h => ?_)
  · rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact w437005 ω 1
  · rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact w256183 (h b (Finset.mem_insert_self b s))
        (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

theorem w923681 {β : Type} (s : Finset β) (f : β → v129527 K dep) (g : β → ℝ) {ω : ι → ℝ}
    (h : ∀ b ∈ s, f b ∈ w271546 p dep K ω (g b)) : ∏ b ∈ s, f b ∈ w271546 p dep K ω (∑ b ∈ s, g b) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (@fun b s hb ih h => ?_)
  · rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact w744031 (w437005 ω 1) le_rfl
  · rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact w294710 (h b (Finset.mem_insert_self b s))
        (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

theorem w506493 (φ : v973332 dep → v129527 K w103486) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ w548977 p w103486 K ω (c v.1.1 * w269440 p v)) (a : v174850 dep) (x : K) :
    aeval φ (monomial a x) ∈ w548977 p w103486 K ω (v957260 p c a) := by
  rw [aeval_monomial, w915279, Finsupp.prod, algebraMap_eq]
  have h := w256183 (w437005 (p := p) ω x) (w351428 a.support (fun v => φ v ^ a v)
    (fun v => (a v : ℝ) * (c v.1.1 * w269440 p v)) fun v _ => w595802 (hφ v) (a v))
  rwa [zero_add] at h

theorem w044226 (φ : v973332 dep → v129527 K w103486) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ w271546 p w103486 K ω (c v.1.1 * w269440 p v)) (a : v174850 dep) (x : K) :
    aeval φ (monomial a x) ∈ w271546 p w103486 K ω (v957260 p c a) := by
  rw [aeval_monomial, w915279, Finsupp.prod, algebraMap_eq]
  have h := w294710 (w744031 (w437005 (p := p) ω x) le_rfl) (w923681 a.support
    (fun v => φ v ^ a v) (fun v => (a v : ℝ) * (c v.1.1 * w269440 p v)) fun v _ => w539713 (hφ v) (a v))
  rwa [zero_add] at h

theorem w603682 (φ : v973332 dep → v129527 K w103486) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ w548977 p w103486 K ω (c v.1.1 * w269440 p v)) {Q : v129527 K dep} {γ : ℝ}
        (hQ : Q ∈ w548977 p dep K c γ) :
    aeval φ Q ∈ w548977 p w103486 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← w423200.1 hQ a ha]
  exact w506493 φ c hφ a _

theorem w206338 (φ : v973332 dep → v129527 K w103486) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ w548977 p w103486 K ω (c v.1.1 * w269440 p v)) {Q : v129527 K dep} {γ : ℝ}
        (hQ : Q ∈ w360719 p dep K c γ) :
    aeval φ Q ∈ w360719 p w103486 K ω γ := by
  rw [Q.as_sum, map_sum]
  exact Submodule.sum_mem _ fun a ha =>
    w543040 (w506493 φ c hφ a _) (w910113.1 hQ a ha)

omit [Fact p.Prime] in
theorem w959188 {κ : Type} {w305083 : κ → ℕ} {φ : κ → ι}
    (h : ∀ k, w305083 k = dep (φ k)) {ω : ι → ℝ}
    {c : κ → ℝ} (hω : ∀ k, ω (φ k) = c k) {γ : ℝ} {Q : v129527 K w305083} (hQ : Q ∈ w548977 p w305083 K c γ) :
    rename (w270500.w405203 φ h) Q ∈ w548977 p dep K ω γ := by
  classical
  have hc : (fun k => ω (φ k)) = c := funext hω
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show v957260 p ω _ = γ
  rw [w270500.w772912, hc]
  exact hQ (mem_support_iff.2 hb)

theorem w178287 {ω : ι → ℝ} {γ : ℝ} {Q : v129527 K dep} (hQ : Q ∈ w548977 p dep K ω γ)
    (w713276 : ∀ b ∈ Q.support, v957260 p ω b ≠ γ) : Q = 0 := by
  by_contra h0
  obtain ⟨b, hb⟩ := (MvPolynomial.ne_zero_iff).1 h0
  exact w713276 b (mem_support_iff.2 hb) (w423200.1 hQ b (mem_support_iff.2 hb))

theorem w175114 {σ : Type} (φ₁ φ₂ : σ → v129527 K w103486) (a : σ →₀ ℕ) (x : K) :
    aeval (fun v => φ₁ v * φ₂ v) (monomial a x) = aeval φ₁ (monomial a (1 : K)) * aeval φ₂
        (monomial a x) := by
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, map_one, one_mul]
  ring

end degrees

section w665400
variable {p : ℕ} [Fact p.Prime]

theorem w406022 {R : Type} [CommRing R] {n : ℕ} (z x y : WittVector p R)
    (h : ∀ i < n, x.coeff i = y.coeff i) {j : ℕ} (hj : j < n) : (z - x).coeff j =
        (z - y).coeff j := by
  have ht : WittVector.truncate n x = WittVector.truncate n y := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]
  have h2 : WittVector.truncate n (z - x) = WittVector.truncate n (z - y) := by
    rw [map_sub, map_sub, ht]
  have h3 := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h2
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h3

theorem w952737 {σ R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (x : σ → WittVector p R)
    (G : MvPolynomial σ ℤ) : WittVector.map g (aeval x G) = aeval
        (fun i => WittVector.map g (x i)) G := by
  exact AlgHom.congr_fun (MvPolynomial.comp_aeval (f := x) (WittVector.map g).toIntAlgHom) G

theorem w096190 (e : ℕ) :
    (X 0 - X 1 : MvPolynomial (Fin 2) ℤ).IsWeightedHomogeneous (fun _ => e) e := by
  have h0 := isWeightedHomogeneous_X ℤ (fun _ : Fin 2 => e) 0
  have h1 := isWeightedHomogeneous_X ℤ (fun _ : Fin 2 => e) 1
  have h : (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) ∈ weightedHomogeneousSubmodule ℤ
      (fun _ : Fin 2 => e) e :=
    Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h0)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h1)
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 h

end w665400

abbrev w857415 (n : ℕ) : Option (Fin 3) → ℕ := fun _ => n

def w092745 (ω : Fin 3 → ℝ) (c : ℝ) : Option (Fin 3) → ℝ := fun o => o.elim c ω

def w941826 (a b : ℝ) : Fin 3 → ℝ := fun l => if l = 2 then b else a

def w355209 (p n : ℕ) (a : v174850 (w857415 n)) (o : Option (Fin 3)) : ℝ := (w731930 p a o : ℝ) * p / (p :
    ℝ) ^ n

theorem w369341 (p n : ℕ) (a : v174850 (w857415 n)) (o : Option (Fin
    3)) : 0 ≤ w355209 p n a o :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)

theorem w138488 {p : ℕ} [Fact p.Prime] {n : ℕ} (ω : Fin 3 → ℝ) (c : ℝ) (a : v174850 (w857415
    n)) :
    v957260 p (w092745 ω c) a = ω 0 * w355209 p n a (some 0) + ω 1 * w355209 p n a (some
            1) + ω 2 * w355209 p n a
            (some 2) +
      c * w355209 p n a none := by
  rw [w723958, Fintype.sum_option, Fin.sum_univ_three]
  simp only [w092745, Option.elim_none, Option.elim_some, w355209]
  ring

theorem w369497 (a b : ℝ) : w941826 a b 0 = a := if_neg (by decide)
theorem w391268 (a b : ℝ) : w941826 a b 1 = a := if_neg (by decide)
theorem w518656 (a b : ℝ) : w941826 a b 2 = b := if_pos rfl

theorem w024525 {ω : Fin 3 → ℝ} {c : ℝ} (hω : ∀ l, 0 ≤ ω l) (hc : 0 ≤ c) (o : Option
    (Fin 3)) :
    0 ≤ w092745 ω c o := by
  cases o
  · exact hc
  · exact hω _

theorem w386793 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : Fin
    3) : 0 ≤ w941826 a b l := by
  unfold w941826
  split_ifs
  · exact hb
  · exact ha

section relation
variable (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ)

def w363533 : v129527 (w080701.w702044 p) (w635352 n) →ₐ[w080701.w702044 p] v129527 (w080701.w702044 p) (w857415
    n) :=
  rename (w270500.w405203 (dep := w857415 n) (w103486 := w635352 n)
      (fun i => some (Fin.castSucc i)) fun _ => rfl)

def w420838 : v129527 (w080701.w702044 p) (fun _ : Fin 2 => n) →ₐ[w080701.w702044 p] v129527 (w080701.w702044
    p)
    (w857415 n) :=
  rename (w270500.w405203 (dep := w857415 n) (w103486 := fun _ : Fin 2 => n)
    (fun i => if i = 0 then some 2 else none) fun _ => rfl)

def w496649 : WittVector p (v129527 (w080701.w702044 p) (fun _ : Fin 2 => n)) :=
  w317477 p (fun _ : Fin 2 => n) (w080701.w702044 p) 0 - w317477 p (fun _ : Fin 2 => n) (w080701.w702044 p) 1

def w822296 : WittVector p (v129527 (w080701.w702044 p) (w857415 n)) :=
  w317477 p (w857415 n) (w080701.w702044 p) (some 2) - w317477 p (w857415 n) (w080701.w702044 p) none

def w942376 : WittVector p (v129527 (w080701.w702044 p) fun _ : Fin 3 => n) :=
  WittVector.map (w124469 p n).toRingHom (w419294 p n F)

def w807755 (v : v973332 (w857415 n)) : v129527 (w080701.w702044 p) fun _ : Unit => n :=
  v.1.1.elim (X ⟨((), v.1.2), v.2⟩) fun _ => 1

def w033935 (v : v973332 (w857415 n)) : v129527 (w080701.w702044 p) fun _ : Fin 3 => n :=
  v.1.1.elim 1 fun l => X ⟨(l, v.1.2), v.2⟩

def w446042 (v : v973332 (w857415 n)) : v129527 (w080701.w702044 p) fun _ : Fin 3 => n :=
  ev (w080701.w702044 p) (fun _ : Unit => n) (w597723 p n F) (w807755 p n v) * w033935 p n v

def w950443 : v129527 (w080701.w702044 p) (w857415 n) →ₐ[w080701.w702044 p] v129527
    (w080701.w702044 p) fun _ : Fin 3 => n :=
  aeval (w446042 p n F)

def w182362 : v129527 (w080701.w702044 p) (fun _ : Fin 2 => n) →ₐ[w080701.w702044 p] v129527
    (w080701.w702044 p) fun _ : Fin 3 => n :=
  aeval fun v => if v.1.1 = 0 then X ⟨(2, v.1.2), v.2⟩ else (w942376 p n F).coeff v.1.2

theorem w352773 (j : ℕ) (hj : j < n) : w446042 p n F ⟨(none, j), hj⟩ =
    (w597723 p n F ()).coeff j := by
  show ev _ _ _ (X _) * 1 = _
  rw [mul_one]
  exact aeval_X _ _

theorem w183444 (l : Fin 3) (j : ℕ) (hj : j < n) : w446042 p n F ⟨(some l, j),
    hj⟩ = X
    ⟨(l, j), hj⟩ := by
  show ev _ _ _ 1 * X _ = _
  rw [map_one, one_mul]

theorem w370382 (v : v973332 (w635352 n)) :
    w124469 p n (X v) =
        (X ⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : v129527 (w080701.w702044 p) fun _ : Fin 3 => n) :=
  rename_X _ _

theorem w143778 (q : v129527 (w080701.w702044 p) (w635352 n)) : w950443 p n F
    (w363533 p n q) = w124469 p n q := by
  have h : (w950443 p n F).comp (w363533 p n) = w124469 p n := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, w363533, rename_X, w950443, aeval_X, w370382]
    exact w183444 p n F (Fin.castSucc v.1.1) v.1.2 v.2
  exact AlgHom.congr_fun h q

theorem w677636 (i : Fin 2) :
    WittVector.map (w124469 p n).toRingHom (w317477 p (w635352 n) (w080701.w702044 p) i) =
      w317477 p (fun _ : Fin 3 => n) (w080701.w702044 p) (Fin.castSucc i) :=
  w270500.w023259 (dep := fun _ : Fin 3 => n) (w103486 := w635352 n) (φ := Fin.castSucc)
      (fun _ => rfl) i

theorem w511419 : w597723 p n F () = w317477 p (fun _ : Fin 3 => n)
    (w080701.w702044 p) 2 - w942376 p n F := by
  simp only
      [w597723, w192940, w942376, w419294, w952737, w677636, map_sub,
      aeval_X, aeval_rename] <;> rfl

theorem w398728 {j : ℕ} (hj : j < n) :
    w950443 p n F ((w822296 p n).coeff j) = (w942376 p n F).coeff j := by
  have hm : WittVector.map (w950443 p n F).toRingHom (w317477 p (w857415 n) (w080701.w702044 p) (some
      2)) =
      w317477 p (fun _ : Fin 3 => n) (w080701.w702044 p) 2 := by
    ext1 i
    simp only [WittVector.map_coeff, w317477, WittVector.coeff_mk]
    split_ifs with hi
    · exact (aeval_X (w446042 p n F) _).trans (w183444 p n F 2 i hi)
    · exact map_zero _
  have hg : ∀ i < n,
      (WittVector.map (w950443 p n F).toRingHom (w317477 p (w857415 n) (w080701.w702044 p)
          none)).coeff i =
      (w597723 p n F ()).coeff i := by
    intro i hi
    simp only [WittVector.map_coeff, w317477, WittVector.coeff_mk, dif_pos hi]
    exact (aeval_X (w446042 p n F) _).trans (w352773 p n F i hi)
  calc w950443 p n F ((w822296 p n).coeff j)
      = (WittVector.map (w950443 p n F).toRingHom (w822296 p n)).coeff j :=
        (WittVector.map_coeff (w950443 p n F).toRingHom (w822296 p n) j).symm
    _ = (w317477 p (fun _ : Fin 3 => n) (w080701.w702044 p) 2 -
          WittVector.map (w950443 p n F).toRingHom (w317477 p (w857415 n) (w080701.w702044 p) none)).coeff
              j := by
        rw [w822296, map_sub, hm]
    _ = (w317477 p (fun _ : Fin 3 => n) (w080701.w702044 p) 2 - w597723 p n F ()).coeff j :=
        w406022 _ _ _ hg hj
    _ = (w942376 p n F).coeff j := by rw [w511419, sub_sub_cancel]

variable {p n F}

theorem w280822 (hW : w780991) {d : ℕ} (hF : F.IsHomogeneous d) {j : ℕ} (hj : j < n) :
    (w597723 p n F ()).coeff j ∈
      w548977 p (fun _ : Fin 3 => n) (w080701.w702044 p) (w941826 1 d)
              ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hD := hW p (Fin 2) (fun _ => d) n d j (X 0 - X 1) (w096190 d) hj
  rw [map_sub, aeval_X, aeval_X] at hD
  have h0 : WittVector.map (w182362 p n F).toRingHom (w317477 p (fun _ : Fin 2 => n) (w080701.w702044 p)
      0) =
      w317477 p (fun _ : Fin 3 => n) (w080701.w702044 p) 2 := by
    ext1 i
    simp only [WittVector.map_coeff, w317477, WittVector.coeff_mk]
    split_ifs with hi
    · exact (aeval_X _ _).trans (if_pos rfl)
    · exact map_zero _
  have h1 : ∀ i < n,
      (WittVector.map (w182362 p n F).toRingHom
      (w317477 p (fun _ : Fin 2 => n) (w080701.w702044 p) 1)).coeff i =
      (w942376 p n F).coeff i := by
    intro i hi
    simp only [WittVector.map_coeff, w317477, WittVector.coeff_mk, dif_pos hi]
    exact (aeval_X _ _).trans (if_neg (by simp))
  have hr : (w597723 p n F ()).coeff j = w182362 p n F
      ((w317477 p (fun _ : Fin 2 => n) (w080701.w702044 p) 0 -
      w317477 p (fun _ : Fin 2 => n) (w080701.w702044 p) 1).coeff j) := by
    calc (w597723 p n F ()).coeff j
        = (w317477 p (fun _ : Fin 3 => n) (w080701.w702044 p) 2 - w942376 p n F).coeff j :=
            by rw [w511419]
      _ = (w317477 p (fun _ : Fin 3 => n) (w080701.w702044 p) 2 -
            WittVector.map (w182362 p n F).toRingHom
                (w317477 p (fun _ : Fin 2 => n) (w080701.w702044 p) 1)).coeff j :=
          (w406022 _ _ _ h1 hj).symm
      _ = (WittVector.map (w182362 p n F).toRingHom (w317477 p (fun _ : Fin 2 => n) (w080701.w702044 p) 0 -
            w317477 p (fun _ : Fin 2 => n) (w080701.w702044 p) 1)).coeff j := by rw [map_sub, h0]
      _ = _ := WittVector.map_coeff _ _ _
  rw [hr, w182362]
  refine w603682 _ (fun _ => (d : ℝ)) ?_ hD
  rintro ⟨⟨l, i⟩, hi⟩
  by_cases hl : l = 0
  · subst hl
    have h := w270500.w236240 (p := p) (K := w080701.w702044 p) (dep := fun _ : Fin 3 => n)
        (ω := w941826 1 d)
      ⟨(2, i), hi⟩ 1
    rw [pow_one, Nat.cast_one, one_mul, w518656] at h
    show (if (0 : Fin 2) = 0 then _ else _) ∈ _
    rw [if_pos rfl]
    exact h
  · have hf := hW p (Fin 2) 1 n d i F hF hi
    have hw : ∀ k : Fin 2, w941826 1 d (Fin.castSucc k) = (((1 : Fin 2 → ℕ) k : ℕ) : ℝ) := by
      intro k
      fin_cases k <;> simp [w941826, Fin.ext_iff]
    have he := w959188 (p := p) (K := w080701.w702044 p) (dep := fun _ : Fin 3 => n)
        (w305083 := w635352 n)
      (φ := Fin.castSucc) (ω := w941826 1 d) (fun _ => rfl) hw hf
    rw [mul_div_assoc] at he
    show (if l = 0 then _ else _) ∈ _
    rw [if_neg hl, w942376, WittVector.map_coeff]
    exact he

theorem w849049 (hW : w780991) (e : ℕ) {w : Option (Fin 3) → ℝ} (hm : w (some 2) = e)
    (hg : w none = e) {j : ℕ} (hj : j < n) :
    (w822296 p n).coeff j ∈ w548977 p (w857415 n) (w080701.w702044 p) w
        ((e : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hD := hW p (Fin 2) (fun _ => e) n e j (X 0 - X 1) (w096190 e) hj
  rw [map_sub, aeval_X, aeval_X] at hD
  have hw : ∀ k : Fin 2, w (if k = 0 then some 2 else none) = (e : ℝ) := by
    intro k
    by_cases hk : k = 0
    · rw [if_pos hk, hm]
    · rw [if_neg hk, hg]
  have w428092 : WittVector.map (w420838 p n).toRingHom (w496649 p n) = w822296 p n := by
    rw [w496649, map_sub, w420838, w270500.w023259,
        w270500.w023259] <;> rfl
  rw [← w428092, WittVector.map_coeff]
  exact w959188 (p := p) (K := w080701.w702044 p) (dep := w857415 n) (w305083 := fun _ : Fin 2 =>
      n)
    (φ := fun i : Fin 2 => if i = 0 then some 2 else none) (ω := w) (c := fun _ => (e : ℝ))
        (fun _ => rfl) hw hD

end relation

end w403962.w926509

end
