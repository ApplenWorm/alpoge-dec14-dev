import P.M11819

noncomputable section
namespace w439130.w078010.w044297
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w906888
open w439130.V.v748001 (w714333)
open w357961.w080701 (w702044)

private theorem w766438 {n N t T c w427540 : ℕ} (hT : 2 ≤ T) (w203463 : w427540 ≤ T)
    (hc : (t + 1) * (4 * (n + 1) * (n * N + 1) * T + n * N + N + 1) ≤ c) :
    2 * ((n * N + 1) * w427540 + 1) ≤ c ∧ n * w427540 * N ≤ (n * N + 1) * w427540 + 1 ∧
    2 * ((n * N + 1) * w427540 + 1) + n * N * (2 * ((n * N + 1) * w427540 + 1)) + (n * N + 1) * T ≤
        2 * c ^ 2 ∧
    (n * N + 1) * T + (n * w427540 + n * (2 * ((n * N + 1) * w427540 + 1) - 1)) * N ≤ 2 * c ^ 2 ∧
    n * (2 * ((n * N + 1) * w427540 + 1)) + n * w427540 ≤ c ∧ (n * N + 1) * T ≤ c ∧
        (n * N + 1) * T * t ≤ c := by
  have e1 : n * w427540 * N = n * N * w427540 := by ring
  have e2 : (n * w427540 + n * (2 * ((n * N + 1) * w427540 + 1) - 1)) * N ≤
      n * N * (w427540 + 2 * ((n * N + 1) * w427540 + 1)) := by
    generalize 2 * ((n * N + 1) * w427540 + 1) = x
    have h1 : n * (x - 1) ≤ n * x := Nat.mul_le_mul_left n (Nat.sub_le x 1)
    calc (n * w427540 + n * (x - 1)) * N ≤ (n * w427540 + n * x) * N := Nat.mul_le_mul_right _ (by omega)
      _ = n * N * (w427540 + x) := by ring
  have w694113 : 4 * (n + 1) * (n * N + 1) * T =
      n * (4 * ((n * N + 1) * T)) + 4 * ((n * N + 1) * T) := by ring
  rw [e1]
  rw [w694113] at hc
  refine (fun h => ?_) e2
  clear e2
  generalize n * N = u at hc h ⊢
  have hB : u * w427540 + w427540 = (u + 1) * w427540 := by ring
  have hb : (u + 1) * w427540 ≤ (u + 1) * T := Nat.mul_le_mul_left _ w203463
  have hX : T ≤ (u + 1) * T := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hu : u + 1 ≤ (u + 1) * T := Nat.le_mul_of_pos_right _ (by omega)
  have hX2 : 2 * (u + 1) ≤ (u + 1) * T := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hT
  have w797787 : n * (4 * ((u + 1) * T)) + 4 * ((u + 1) * T) + u + N + 1 ≤ c :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hc
  have hc1 : u + 1 ≤ c := by omega
  have w009678 : 2 * ((u + 1) * w427540 + 1) + T ≤ c := by omega
  have hcc : c * c ≤ 2 * c ^ 2 := by rw [sq]; omega
  refine ⟨by omega, by omega, ?_, ?_, ?_, by omega, ?_⟩
  · have : 2 * ((u + 1) * w427540 + 1) + u * (2 * ((u + 1) * w427540 + 1)) + (u + 1) * T =
        (u + 1) * (2 * ((u + 1) * w427540 + 1) + T) := by ring
    rw [this]
    exact (Nat.mul_le_mul hc1 w009678).trans hcc
  · have h3 : w427540 + 2 * ((u + 1) * w427540 + 1) ≤ c := by omega
    have h4 := Nat.mul_le_mul_left u h3
    have h5 : u * c + c = (u + 1) * c := by ring
    have w911673 := Nat.mul_le_mul_right c hc1
    omega
  · have h3 : 2 * ((u + 1) * w427540 + 1) + w427540 ≤ 4 * ((u + 1) * T) := by omega
    have h4 := Nat.mul_le_mul_left n h3
    have h5 : n * (2 * ((u + 1) * w427540 + 1)) + n * w427540 = n * (2 * ((u + 1) * w427540 + 1) + w427540) := by ring
    omega
  · have h3 : (u + 1) * T * t ≤ (t + 1) *
        (n * (4 * ((u + 1) * T)) + 4 * ((u + 1) * T) + u + N + 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
    omega

namespace v999155
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : v999155 p α β κ)

open w439130.V.v801307.w468141 w439130.w966260.w249689

private def v392561 (j : ℕ) : Submodule (w702044 p) D.Field where
  carrier := {y | ∃ Q : w007973 (w702044 p) D.n α, algebraMap _ D.Field Q =
      algebraMap _ D.Field D.w691975 ^ D.w657352 * y ∧
    D.w799342 Q ∈ (D.w767405 j ⊔ D.w175660) * w271546 p _ (w702044 p) 1 (D.c ^ 2 : ℕ)}
  add_mem' := by
    rintro y y' ⟨Q, hQ, hl⟩ ⟨Q', hQ', hl'⟩
    exact ⟨Q + Q', by rw [map_add, hQ, hQ', mul_add], by rw [map_add]; exact add_mem hl hl'⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro r y ⟨Q, hQ, hl⟩
    refine ⟨r • Q, ?_, by rw [map_smul]; exact Submodule.smul_mem _ r hl⟩
    simp only [Algebra.smul_def, map_mul, hQ, ← IsScalarTower.algebraMap_apply]
    ring

private theorem w923527 (j : ℕ) : D.w767405 j ≤ D.w767405 (j + 1) := by
  simp only [w767405, w793878, w439130.null]
  exact le_sup_left

private theorem w838932 (a : ℕ) : D.w767405 (3 * a) ≤ D.w767405 (3 * (a + 1)) := by
  rw [show 3 * (a + 1) = 3 * a + 1 + 1 + 1 by ring]
  exact (D.w923527 _).trans ((D.w923527 _).trans (D.w923527 _))

private theorem w012505 {b : ℝ} (m : ℕ) : D.v814383 b ^ m ≤ D.v814383 (m * b) := by
  induction m with
  | zero => simpa using Submodule.one_le.2 D.w913935
  | succ m ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ((D.w775845 _ _).trans (D.v199028 ?_))
    push_cast
    linarith

private theorem w704898 (𝒞 : ℕ → Submodule (w702044 p) D.Field) (h𝒞 : D.w779231 𝒞) {a : ℕ}
    (ha : a ≤ D.len) :
    𝒞 a ⊔ D.v064536 ≤ D.v814383 ((D.N + 1) * D.k : ℕ) := by
  refine sup_le ?_ (D.w080048.trans (D.v199028 (Nat.cast_le.2 (by nlinarith))))
  cases a with
  | zero => rw [h𝒞.1]; exact bot_le
  | succ a => exact (h𝒞.2.1 a (by omega)).1.trans (D.v199028 (Nat.cast_le.2 (by nlinarith)))

private theorem w995098 : (D.N + 1) * D.k + D.k ≤ D.v225305 := by
  unfold v225305
  nlinarith

private theorem w034139 (𝒞 : ℕ → Submodule (w702044 p) D.Field) (h𝒞 : D.w779231 𝒞) {a : ℕ}
    (ha : a ≤ D.len) : (𝒞 a ⊔ D.v064536) * D.v814383 D.k ≤ D.v814383 D.v225305 :=
  (mul_le_mul' (D.w704898 𝒞 h𝒞 ha) le_rfl).trans ((D.w775845 _ _).trans
    (D.v199028 (by exact_mod_cast D.w995098)))

private theorem w444465 {y : D.Field} (hy : y ∈ D.v814383 D.w184295) :
    ∃ Q ∈ w271546 p (fun _ : α => D.n) (w702044 p) 1 ((D.n * D.N + 1) * D.w184295 : ℕ),
      algebraMap _ D.Field Q = algebraMap _ D.Field D.w691975 ^ D.w657352 * y :=
  D.w125096 hy

private theorem w378073 (𝒞 : ℕ → Submodule (w702044 p) D.Field) (h𝒞 : D.w779231 𝒞) {a : ℕ}
    (ha : a < D.len)
    {q : D.Field} (hq : q ∈ 𝒞 (a + 1) ⊔ D.v064536) :
    ∃ (P R : w007973 (w702044 p) D.n (α ⊕ β)) (o v : D.Field),
      (P ∈ w271546 p _ (w702044 p) (D.τ ∘ .inl) (D.γ a) ∧ P ∈ w271546 p _ (w702044 p) 1 D.k ∧
          R ∈ w271546 p _ (w702044 p) 1 D.k ∧
        D.w032541 (P - w397321 p (w702044 p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.v064536) * D.v814383 D.k) ∧
      o ∈ D.v814383 D.k ∧ v ∈ (𝒞 a ⊔ D.v064536) * D.v814383 D.k ∧ q = D.w032541 P * o + v := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
  obtain ⟨P, R, h1, h2, h3, h4, h5⟩ := (h𝒞.2.1 a ha).2 y hy
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 h4
  obtain ⟨o, ho, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy₁
  refine ⟨P, R, o, y₂ + z, ⟨h1, h2, h3, h5⟩, ho, add_mem hy₂ ?_, by ring⟩
  simpa using Submodule.mul_mem_mul (Submodule.mem_sup_right hz)
    (D.v199028 (Nat.cast_nonneg D.k) D.w913935)

private theorem w561226 (F : w007973 (w702044 p) D.n α) : D.w091450 (pull p (w702044 p) D.n .inl F) =
    D.w799342 F := by
  have h1 : pull p (w702044 p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (w702044 p) _ (fun s => w317477 p (fun _ : α ⊕ β => D.n) (w702044 p) (Sum.inl s)) F := rfl
  rw [w091450, w799342, h1, w439130.w966260.w279396.w084816]
  simp only [w439130.V.v801307.w468141.w634049]
  rfl

private theorem w949472 : D.w799342 D.w691975 ∈ w271546 p _ (w702044 p) 1 D.N := by
  have : CharP (w702044 p) p := inferInstance
  rw [← D.w561226, D.w967646]
  exact (D.w572395 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 _ _
    (by rw [Pi.one_comp]; exact w439130.V.v801307.w338814.w974630
          (β := β) D.w054410 D.w827875)

private theorem w434450 {ω : (α ⊕ β) ⊕ Bool → ℝ} {b : ℝ} {Q : w007973 (w702044 p) D.n α}
    (hQ : Q ∈ w271546 p _ (w702044 p) (ω ∘ fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool)) b) :
    D.w799342 Q ∈ w271546 p _ (w702044 p) ω b :=
  (D.w572395 (fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool))
    (Sum.inl_injective.comp Sum.inl_injective)).1 ω b Q hQ

private theorem w329335 {ι : Type} {ω : ι → ℝ} {t b : ℝ} (ht : 0 ≤ t) (hω : ∀ l, ω l ≤ t)
    {Q : w007973 (w702044 p) D.n ι} (h : Q ∈ w271546 p _ (w702044 p) 1 b) : Q ∈ w271546 p _ (w702044 p) ω (b * t) := by
  refine w606670.2 fun m hm => (w946431 (ω' := fun _ => t) hω m).trans ?_
  have e : v957260 p (fun _ : ι => t) m = v957260 p 1 m * t := by
    simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Pi.one_apply, one_mul,
        nsmul_eq_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (w606670.1 h m hm) ht

private theorem w923681 {ι : Type} (s : Finset ι) (f : ι → w007973 (w702044 p) D.n (α ⊕ β)) {b : ℝ}
    (h : ∀ i ∈ s, f i ∈ w271546 p _ (w702044 p) 1 b) : ∏ i ∈ s, f i ∈ w271546 p _ (w702044 p) 1 (s.card * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w860551 (p := p) (K := w702044 p) (ω := 1)
               (dep := fun _ : α ⊕ β => D.n) le_rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine w439130.V.v801307.w338814.w282860
      (w294710 (h i (Finset.mem_insert_self i s))
          (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (le_of_eq ?_)
    push_cast
    ring

private theorem w985936 (m : ℕ) : (m : Submodule (w702044 p) D.Field) ≤ 1 := by
  induction m with
  | zero => rw [Nat.cast_zero, Submodule.zero_eq_bot]; exact bot_le
  | succ m ih => rw [Nat.cast_succ, Submodule.add_eq_sup]; exact sup_le ih le_rfl

private theorem w102273 {A B : Submodule (w702044 p) D.Field} {x y : ℝ} (hA : A ≤ D.v814383 x)
    (hB : B ≤ D.v814383 y) :
    A * B ≤ D.v814383 (x + y) :=
  (mul_le_mul' hA hB).trans (D.w775845 x y)

private def w668408 (𝒞 : ℕ → Submodule (w702044 p) D.Field) (a : ℕ) (P : w007973 (w702044 p) D.n (α ⊕ β)) : Prop :=
  ∃ R : w007973 (w702044 p) D.n (α ⊕ β), P ∈ w271546 p _ (w702044 p) (D.τ ∘ .inl) (D.γ a) ∧ P ∈ w271546 p _ (w702044 p) 1 D.k ∧
    R ∈ w271546 p _ (w702044 p) 1 D.k ∧ D.w032541 (P - w397321 p (w702044 p) D.n (D.u a) * R) ∈
        (𝒞 a ⊔ D.v064536) * D.v814383 D.k

private def w031347 (𝒞 : ℕ → Submodule (w702044 p) D.Field) (a : ℕ) : Submodule (w702044 p) D.Field :=
  Submodule.span (w702044 p) (D.w032541 '' {P | D.w668408 𝒞 a P})

private def w913290 (𝒞 : ℕ → Submodule (w702044 p) D.Field) (a j : ℕ) : Submodule (w702044 p) D.Field :=
  Submodule.span (w702044 p)
    {y | ∃ P : Fin j → w007973 (w702044 p) D.n (α ⊕ β), (∀ i, D.w668408 𝒞 a (P i)) ∧ y =
        D.w032541 (∏ i, P i)}

private theorem w098379 (𝒞 : ℕ → Submodule (w702044 p) D.Field) (a : ℕ) :
    D.w031347 𝒞 a ≤ D.v814383 ((D.N + 1) * D.k : ℕ) :=
  Submodule.span_le.2 (by rintro _ ⟨P, ⟨R, -, hP, -, -⟩, rfl⟩; exact D.w688276 hP)

private theorem w870278 (𝒞 : ℕ → Submodule (w702044 p) D.Field) (a j : ℕ) :
    D.w031347 𝒞 a ^ j ≤ D.w913290 𝒞 a j := by
  induction j with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact Submodule.subset_span ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ j ih =>
    rw [pow_succ']
    refine (mul_le_mul' le_rfl ih).trans ?_
    rw [w031347, w913290, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨P₀, hP₀, rfl⟩, _, ⟨P, hP, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨Fin.cons P₀ P, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hP₀
      · simpa using hP i
    · rw [Fin.prod_univ_succ, map_mul]
      simp

private theorem w571774 (𝒞 : ℕ → Submodule (w702044 p) D.Field) (h𝒞 : D.w779231 𝒞) {a : ℕ}
    (ha : a ≤ D.len) :
    (𝒞 a ⊔ D.v064536) ^ ((D.H + 2) ^ a) * D.v814383 (D.w810337 a) ≤ D.v814383 D.w184295 := by
  refine (D.w102273 ((pow_le_pow_left' (D.w704898 𝒞 h𝒞 ha) _).trans (D.w012505 _))
    le_rfl).trans (D.v199028 ?_)
  have h := D.w825157 ha
  have h' : (((D.H + 2) ^ a * ((D.N + 1) * D.k) + D.w810337 a : ℕ) : ℝ) ≤ D.w184295 := by
    exact_mod_cast (by omega : (D.H + 2) ^ a * ((D.N + 1) * D.k) + D.w810337 a ≤ D.w184295)
  push_cast at h' ⊢
  linarith

private theorem w649346 (𝒞 : ℕ → Submodule (w702044 p) D.Field) (h𝒞 : D.w779231 𝒞) {a : ℕ}
    (ha : a ≤ D.len)
    (w062250 : D.w576900 𝒞 a) :
    (𝒞 a ⊔ D.v064536) ^ ((D.H + 2) ^ a) * D.v814383 (D.w810337 a) ≤ D.v392561 (3 * a) := by
  intro y hy
  obtain ⟨Q, -, hQ⟩ := D.w444465 (D.w571774 𝒞 h𝒞 ha hy)
  exact ⟨Q, hQ, w062250 y hy Q hQ⟩

private theorem w645025 {i j : ℕ} (h : D.w767405 i ≤ D.w767405 j) : D.v392561 i ≤ D.v392561 j := by
  rintro y ⟨Q, hQ, hl⟩
  exact ⟨Q, hQ, mul_le_mul' (sup_le_sup_right h _) le_rfl hl⟩

private theorem w280988 (𝒞 : ℕ → Submodule (w702044 p) D.Field) (h𝒞 : D.w779231 𝒞) {a : ℕ}
    (ha : a < D.len)
    (w062250 : D.w576900 𝒞 a) (P : Fin ((D.H + 1) * (D.H + 2) ^ a) → w007973 (w702044 p) D.n (α ⊕ β))
    (hP : ∀ i, D.w668408 𝒞 a (P i)) {z : D.Field} {w007793 : ℕ} (hz : z ∈ D.v814383 w007793)
    (hb : (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) + w007793 ≤ D.w184295) :
    D.w032541 (∏ i, P i) * z ∈ D.v392561 (3 * (a + 1)) := by
  choose R hR using hP
  have w057948 : ∏ i, P i ∈ w271546 p _ (w702044 p) 1 (((D.H + 1) * (D.H + 2) ^ a * D.k : ℕ) : ℝ) := by
    have := D.w923681 Finset.univ P fun i _ => (hR i).2.1
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hgA := D.w688276 w057948
  have hy : D.w032541 (∏ i, P i) * z ∈ D.v814383 D.w184295 :=
    D.v199028 (by exact_mod_cast hb) (D.w775845 _ _ (Submodule.mul_mem_mul hgA hz))
  have hz' : z ∈ D.v814383 D.w184295 := D.v199028
      (by exact_mod_cast (show w007793 ≤ D.w184295 by omega)) hz
  obtain ⟨Q, w308868, hQ⟩ := D.w444465 hy
  obtain ⟨O, w868129, hO⟩ := D.w444465 hz'
  obtain ⟨w272274, w347501, w556976⟩ := D.w125096 hgA
  refine ⟨Q, hQ, ?_⟩
  have w944431 : 2 ≤ D.w184295 := by
    have hh : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
    have hw : 1 ≤ D.v225305 := Nat.mul_pos (by omega) (by omega)
    unfold w184295
    calc 2 = 2 * 1 * 1 := by norm_num
      _ ≤ 2 * D.v225305 * (D.H + 2) ^ (2 * D.len) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hw) hh
  obtain ⟨hn1, hn2, hn3, w520164, w748074, w727210, w610931⟩ := w766438 (t := D.t) w944431
    (show (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) ≤ D.w184295 by omega) D.w853265
  set w427540 := (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) with w203463
  set b := (D.n * D.N + 1) * w427540 + 1 with hb'
  have hrel : w272274 * O = D.w691975 ^ (D.n * w427540) * Q := by
    apply IsFractionRing.injective (w007973 (w702044 p) D.n α) D.Field
    rw [map_mul, map_mul, map_pow, w556976, hO, hQ, show D.w657352 = D.n * D.w184295 from rfl]
    ring
  have hst : D.w091450 (D.T (∏ i, P i)) ∈ D.w767405 (3 * a + 2) :=
    D.w720948 𝒞 h𝒞 ha w062250 P R hR
  have w051119 : 2 * b ≤ D.k' :=
    hn1.trans ((Nat.le_self_pow (by norm_num) _ : D.c ≤ D.c ^ 3).trans D.w724485)
  have w914168 : ∏ i, P i ∈ w271546 p _ (w702044 p) 1 (b : ℝ) := by
    have h1 : (D.H + 1) * (D.H + 2) ^ a * D.k ≤ w427540 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h2 : w427540 ≤ (D.n * D.N + 1) * w427540 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h3 : (D.H + 1) * (D.H + 2) ^ a * D.k ≤ b := by omega
    exact w439130.V.v801307.w338814.w282860 w057948 (by exact_mod_cast h3)
  have w215758 : w272274 ∈ w271546 p _ (w702044 p) 1 (b : ℝ) :=
    w439130.V.v801307.w338814.w282860 w347501
        (by exact_mod_cast (show (D.n * D.N + 1) * w427540 ≤ b by omega))
  have w592256 := D.transfer (by omega) w051119 hn2 w914168 w215758 w556976.symm
  have w881007 : D.w799342 w272274 * D.w799342 O = D.w799342 D.w691975 ^ (D.n * w427540) * D.w799342 Q := by
    rw [← map_mul, hrel, map_mul, map_pow]
  have w759487 : D.w799342 D.w691975 ^ (D.n * (2 * b) + D.n * w427540) * D.w799342 Q =
      D.w091450 (D.T (∏ i, P i)) * (D.w799342 O * D.w799342
          D.w691975 ^ (D.n * w427540 + D.n * (2 * b - 1))) -
        (D.w799342 D.w691975 ^ (D.n * w427540 + D.n * (2 * b - 1)) * D.w091450 (D.T (∏ i, P i)) -
          D.w799342 D.w691975 ^ (D.n * (2 * b)) * D.w799342 w272274) * D.w799342 O := by
    linear_combination (-(D.w799342 D.w691975 ^ (D.n * (2 * b)))) * w881007
  have w385837 : D.w799342 O ∈ w271546 p _ (w702044 p) 1 (((D.n * D.N + 1) * D.w184295 : ℕ) : ℝ) :=
    D.w434450 (by rw [Pi.one_comp]; exact w868129)
  have w098827 := w294710 w385837 (w539713 D.w949472 (D.n * w427540 + D.n * (2 * b - 1)))
  have hmem : D.w799342 D.w691975 ^ (D.n * (2 * b) + D.n * w427540) * D.w799342 Q ∈
      (D.w767405 (3 * a + 2) ⊔ D.w175660) * w271546 p _ (w702044 p) 1 ((2 * D.c ^ 2 : ℕ) : ℝ) := by
    rw [w759487]
    refine sub_mem ?_ ?_
    · refine w500730 le_rfl ?_ (Submodule.mul_mem_mul (Submodule.mem_sup_left hst) w098827)
      exact_mod_cast w520164
    · refine w500730 le_sup_right ?_ (w413573 w592256 w385837)
      exact_mod_cast hn3
  have hB : D.w799342 Q ∈ w271546 p _ (w702044 p) 1 (D.c : ℝ) :=
    w439130.V.v801307.w338814.w282860 (D.w434450 (by rw [Pi.one_comp]; exact w308868))
      (by exact_mod_cast w727210)
  have w190944 : D.w799342 Q ∈ w271546 p _ (w702044 p) D.τ (D.c : ℝ) :=
    w439130.V.v801307.w338814.w282860 (D.w434450
      (D.w329335 (ω := D.τ ∘ fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool))
          (t := D.t)
        (Nat.cast_nonneg _) (fun l => (D.w270539 _).2) w308868)) (by exact_mod_cast w610931)
  have hcan := D.w427541 (j := 3 * a + 2) (by omega) w748074 le_rfl hB w190944 hmem
  rw [show 3 * (a + 1) = 3 * a + 2 + 1 by ring]
  have h1 : D.w799342 Q * 1 ∈ (D.w767405 (3 * a + 2 + 1) ⊔ D.w175660) * w271546 p _ (w702044 p) 1
      ((D.c ^ 2 : ℕ) : ℝ) :=
    Submodule.mul_mem_mul (Submodule.mem_sup_left hcan) (w860551 (by positivity))
  rwa [mul_one] at h1

theorem w729975 (𝒞 : ℕ → Submodule (w702044 p) D.Field) (h𝒞 : D.w779231 𝒞) {a : ℕ} (ha : a < D.len)
    (w062250 : D.w576900 𝒞 a) : D.w576900 𝒞 (a + 1) := by
  intro y hy Q hQ
  suffices hg : y ∈ D.v392561 (3 * (a + 1)) by
    obtain ⟨Q', hQ', hl⟩ := hg
    have : Q = Q' := IsFractionRing.injective (w007973 (w702044 p) D.n α) D.Field (hQ.trans hQ'.symm)
    subst this
    exact hl
  have hM : (D.H + 2) ^ (a + 1) = (D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a := by
    rw [pow_succ]; ring
  have w473490 : ((D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a) * D.v225305 + D.w810337 (a + 1) ≤
      D.w810337 a := by
    have h := D.w295890 ha
    have : ((D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a) * D.v225305 ≤
        D.v225305 * ((D.H + 1) * (D.H + 2) ^ (a + 1)) := by
      rw [← hM, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    omega
  have w721361 : D.w810337 a ≤ D.w184295 := by
    have := D.w825157 ha.le; omega
  have w368782 : (D.N + 1) * D.k + D.k ≤ D.v225305 := D.w995098
  have w988464 : D.v814383 D.k ≤ D.v814383 D.k := le_rfl
  have w244328 : D.w031347 𝒞 a * D.v814383 D.k ≤ D.v814383 D.v225305 :=
    (D.w102273 (D.w098379 𝒞 a) w988464).trans (D.v199028 (by exact_mod_cast w368782))
  have w638798 : (𝒞 a ⊔ D.v064536) * D.v814383 D.k ≤ D.v814383 D.v225305 := D.w034139 𝒞 h𝒞 ha.le
  have w683248 : ∀ {Z : Submodule (w702044 p) D.Field} {x : ℕ}, Z ≤ D.v814383 x → ∀ j : ℕ, Z ^ j ≤
      D.v814383 (j * x : ℕ) :=
    fun w512847 j => (pow_le_pow_left' w512847 j).trans ((D.w012505 j).trans (by push_cast; exact le_rfl))
  have hsup : 𝒞 (a + 1) ⊔ D.v064536 ≤
      D.w031347 𝒞 a * D.v814383 D.k ⊔ (𝒞 a ⊔ D.v064536) * D.v814383 D.k := by
    intro q hq
    obtain ⟨P, R, o, v, hPR, ho, w573381, rfl⟩ := D.w378073 𝒞 h𝒞 ha hq
    exact Submodule.mem_sup.2 ⟨_, Submodule.mul_mem_mul
        (Submodule.subset_span ⟨P, ⟨R, hPR⟩, rfl⟩) ho, v, w573381, rfl⟩
  refine ((mul_le_mul' (pow_le_pow_left' hsup _) le_rfl).trans ?_) hy
  rw [← Submodule.add_eq_sup, add_pow, Finset.sum_mul, hM]
  refine Finset.sum_induction _ (· ≤ D.v392561 (3 * (a + 1)))
    (fun A B hA hB => by rw [Submodule.add_eq_sup]; exact sup_le hA hB)
    (by rw [Submodule.zero_eq_bot]; exact bot_le) fun j hj => ?_
  have w493926 : j ≤ (D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a :=
      Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  refine (mul_le_mul' (mul_le_mul' le_rfl (D.w985936 _)) le_rfl).trans ?_
  rw [mul_one]
  generalize hL : (D.H + 1) * (D.H + 2) ^ a = L at w493926 w473490 ⊢
  generalize hm : (D.H + 2) ^ a = m at w493926 w473490 ⊢
  rcases le_or_gt j L with w005394 | w005394
  ·
    obtain ⟨r, hr⟩ : ∃ r, m + L - j = m + r := ⟨L - j, by omega⟩
    have e : (D.w031347 𝒞 a * D.v814383 D.k) ^ j *
        ((𝒞 a ⊔ D.v064536) * D.v814383 D.k) ^ (m + L - j) *
        D.v814383 (D.w810337 (a + 1)) = (𝒞 a ⊔ D.v064536) ^ m * (D.v814383 D.k ^ m *
          ((𝒞 a ⊔ D.v064536) * D.v814383 D.k) ^ r * (D.w031347 𝒞 a * D.v814383 D.k) ^ j *
            D.v814383 (D.w810337 (a + 1))) := by
      rw [hr, pow_add, mul_pow]; ring
    rw [e]
    refine (mul_le_mul' le_rfl ?_).trans
        ((show (𝒞 a ⊔ D.v064536) ^ m * D.v814383 (D.w810337 a) ≤ D.v392561 (3 * a) by
      rw [← hm]; exact D.w649346 𝒞 h𝒞 ha.le w062250).trans
      (D.w645025 (D.w838932 a)))
    refine (D.w102273 (D.w102273 (D.w102273 (w683248 w988464 m) (w683248 w638798 r)) (w683248 w244328 j))
        le_rfl).trans
      (D.v199028 ?_)
    have : m * D.k + r * D.v225305 + j * D.v225305 + D.w810337 (a + 1) ≤ D.w810337 a := by
      have h1 : m * D.k ≤ m * D.v225305 := Nat.mul_le_mul_left _ (by omega)
      have h2 : r * D.v225305 + j * D.v225305 = L * D.v225305 := by rw [← Nat.add_mul]; congr 1; omega
      have h3 : (m + L) * D.v225305 = m * D.v225305 + L * D.v225305 := Nat.add_mul _ _ _
      omega
    exact_mod_cast this
  ·
    obtain ⟨s, rfl⟩ : ∃ s, j = L + s := ⟨j - L, by omega⟩
    have e : (D.w031347 𝒞 a * D.v814383 D.k) ^ (L + s) *
        ((𝒞 a ⊔ D.v064536) * D.v814383 D.k) ^ (m + L - (L + s)) *
        D.v814383 (D.w810337 (a + 1)) = D.w031347 𝒞 a ^ L * (D.v814383 D.k ^ L *
          (D.w031347 𝒞 a * D.v814383 D.k) ^ s * ((𝒞 a ⊔ D.v064536) * D.v814383 D.k) ^ (m - s) *
            D.v814383 (D.w810337 (a + 1))) := by
      rw [show m + L - (L + s) = m - s by omega, pow_add, mul_pow]; ring
    rw [e]
    have w091877 : (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) +
        (L * D.k + s * D.v225305 + (m - s) * D.v225305 + D.w810337 (a + 1)) ≤ D.w184295 := by
      rw [hL]
      have h1 : (D.N + 1) * (L * D.k) + L * D.k ≤ L * D.v225305 := by
        have := Nat.mul_le_mul_left L w368782
        have e1 : L * ((D.N + 1) * D.k + D.k) = (D.N + 1) * (L * D.k) + L * D.k := by ring
        omega
      have h2 : s * D.v225305 + (m - s) * D.v225305 = m * D.v225305 := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : (m + L) * D.v225305 = m * D.v225305 + L * D.v225305 := Nat.add_mul _ _ _
      omega
    have w477261 : D.v814383 D.k ^ L * (D.w031347 𝒞 a * D.v814383 D.k) ^ s *
        ((𝒞 a ⊔ D.v064536) * D.v814383 D.k) ^ (m - s) * D.v814383 (D.w810337 (a + 1)) ≤
          D.v814383 (L * D.k + s * D.v225305 + (m - s) * D.v225305 + D.w810337 (a + 1) : ℕ) :=
      (D.w102273 (D.w102273 (D.w102273 (w683248 w988464 L) (w683248 w244328 s)) (w683248 w638798 (m - s)))
          le_rfl).trans
        (D.v199028 (by push_cast; exact le_rfl))
    refine (mul_le_mul' (D.w870278 𝒞 a L) w477261).trans ?_
    refine Submodule.mul_le.2 fun x hx z hz => ?_
    refine Submodule.span_induction (p := fun x _ => x * z ∈ D.v392561 (3 * (a + 1))) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨P, hP, rfl⟩
      subst hL
      exact D.w280988 𝒞 h𝒞 ha w062250 P hP hz w091877
    · rw [zero_mul]; exact (D.v392561 (3 * (a + 1))).zero_mem
    · intro x y _ _ hx hy
      rw [add_mul]; exact add_mem hx hy
    · intro r x _ hx
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

end v999155
end w439130.w078010.w044297
