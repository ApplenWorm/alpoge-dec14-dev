import P.M89658
import P.M40766
import P.M51753

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389)
open w439130.E.w816080 (v987712)

namespace w895936

structure w456370 (A : v166225) (n : ℕ) (𝒮 : Type) where
  V : Type
  R : Type
  w091526 : Fintype V
  w121722 : DecidableEq V
  w020107 : Fintype R
  w821140 : DecidableEq R
  Z : V → v936915
  z : V → ℝ
  w : R → 𝒮 ⊕ V → A.v129527
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ
  I : Finset v642603

attribute [local instance] w456370.w091526 w456370.w121722 w456370.w020107 w456370.w821140

variable {A : v166225} {n : ℕ} {𝒮 : Type} [Fintype 𝒮] [DecidableEq 𝒮]

def w042321 (K : v479324 A n) (Z₀ : 𝒮 → v936915) (z₀ : 𝒮 → ℝ) (I₀ : Finset v642603) (s : w456370 A n 𝒮)
    (p : w354531 × (s.V → v936915) × Finset v642603) : Prop :=
  w746031 I₀ p.1 ∧ Disjoint I₀ p.2.2 ∧ (∀ α, DependsOn (Sum.elim s.Z p.2.1 α) (p.2.2 : Set v642603)) ∧
    (∀ P, w999350 P fun α => w264735 s.w α ∘ Sum.inr) ∧
    w931289 (Sum.elim Z₀ (Sum.elim s.Z p.2.1)) (Sum.elim z₀ (Sum.elim s.z s.z)) 0 ∧
    K.w765278 (Sum.elim Z₀ (Sum.elim s.Z p.2.1)) (w264735 s.w) (w272303 s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    w113447 K.S (w272303 s.a s.a) 0 = √2 * w113447 K.S s.a 0

open Classical in
def v918387 (K : v479324 A n) (Z₀ : 𝒮 → v936915) (z₀ : 𝒮 → ℝ) (I₀ : Finset v642603) (s : w456370 A n 𝒮) :
    w354531 × (s.V → v936915) × Finset v642603 :=
  if h : ∃ p, w042321 K Z₀ z₀ I₀ s p then h.choose else (1, s.Z, s.I)

theorem w782444 {K : v479324 A n} {Z₀ : 𝒮 → v936915} {z₀ : 𝒮 → ℝ} {I₀ : Finset v642603}
    {s : w456370 A n 𝒮} (h : ∃ p, w042321 K Z₀ z₀ I₀ s p) :
    w042321 K Z₀ z₀ I₀ s (v918387 K Z₀ z₀ I₀ s) := by
  unfold v918387
  split
  · next h' => exact h'.choose_spec
  · contradiction

theorem w780083 (I₀ : Finset v642603) : w746031 I₀ 1 := by
  unfold w746031
  exact w080701.w361524.mpr (one_mem _)

theorem w294346 (K : v479324 A n) (Z₀ : 𝒮 → v936915) (z₀ : 𝒮 → ℝ) (I₀ : Finset v642603)
    (s : w456370 A n 𝒮) : w746031 I₀ (v918387 K Z₀ z₀ I₀ s).1 := by
  unfold v918387
  split
  · next h => exact h.choose_spec.1
  · exact w780083 I₀

def next (K : v479324 A n) (Z₀ : 𝒮 → v936915) (z₀ : 𝒮 → ℝ) (I₀ : Finset v642603) (s : w456370 A n 𝒮) :
    w456370 A n 𝒮 where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  w091526 := inferInstance
  w121722 := inferInstance
  w020107 := inferInstance
  w821140 := inferInstance
  Z := Sum.elim s.Z (v918387 K Z₀ z₀ I₀ s).2.1
  z := Sum.elim s.z s.z
  w := w264735 s.w
  a := w272303 s.a s.a
  y := s.y ⊞₂ (v918387 K Z₀ z₀ I₀ s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1
  I := (v918387 K Z₀ z₀ I₀ s).2.2

def w767405 (K : v479324 A n) (Z₀ : 𝒮 → v936915) (z₀ : 𝒮 → ℝ) (I₀ : Finset v642603) (s₀ : w456370 A n 𝒮) :
    ℕ → w456370 A n 𝒮
  | 0 => s₀
  | l + 1 => next K Z₀ z₀ I₀ (w767405 K Z₀ z₀ I₀ s₀ l)

structure w620518 (K : v479324 A n) (Z₀ : 𝒮 → v936915) (z₀ : 𝒮 → ℝ) (I₀ : Finset v642603) (N : ℕ)
    (g : ℝ) (l : ℕ) (s : w456370 A n 𝒮) : Prop where
  w024166 : w931289 (Sum.elim Z₀ s.Z) (Sum.elim z₀ s.z) 0
  size : ∀ α, K.w922789 ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  w821279 : Disjoint I₀ s.I
  dep : ∀ α, DependsOn (s.Z α) (s.I : Set v642603)
  frame : ∀ P, w999350 P fun α => s.w α ∘ Sum.inr
  rep : K.w765278 (Sum.elim Z₀ s.Z) s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.w485201 60 + 1)
  w361913 : s.c + 1 = 2 ^ (l + 1)
  gram : w113447 K.S s.a 0 = √2 ^ l * g

theorem w089393 {K : v479324 A n} (hK : K.w306008) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem w922101 {K : v479324 A n} (hK : K.w306008) (hD : w508206) {Z₀ : 𝒮 → v936915} {z₀ : 𝒮 → ℝ}
    {I₀ : Finset v642603} (w901225 : ∀ s, DependsOn (Z₀ s) (I₀ : Set v642603)) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : w456370 A n 𝒮} (hl : l < K.j₀) (I : w620518 K Z₀ z₀ I₀ N g l s) :
    w620518 K Z₀ z₀ I₀ N g (l + 1) (next K Z₀ z₀ I₀ s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := w089393 hK hl
    have h₂ := hK.w695891 (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.w361913]
  obtain ⟨g', Z', I', hk, hdisj, w578199, hframe, w651147, hrep, w156420⟩ :=
    hD K hK Z₀ s.Z z₀ s.z I₀ s.I s.w s.a s.y s.e 100 s.c I.w024166 I.w821279 w901225 I.dep I.frame I.rep hc
  obtain ⟨_, d₁, e₁, f₁, c₁, r₁, g₁⟩ :=
    w782444 ⟨(g', Z', I'), hk, hdisj, w578199, hframe, w651147, hrep, w156420⟩
  refine ⟨c₁, ?_, ?_, d₁, e₁, f₁, r₁, ?_, ?_, ?_⟩
  · rintro (α | α) <;> exact I.size α
  · change Fintype.card (s.V ⊕ s.V) ≤ 2 ^ (l + 1) * N
    rw [Fintype.card_sum, pow_succ]
    linarith [I.card]
  · change 2 * s.e + 1 + 1 = 2 ^ (l + 1) * (K.w485201 60 + 1)
    rw [pow_succ]
    linear_combination 2 * I.err
  · change 2 * s.c + 1 + 1 = 2 ^ (l + 1 + 1)
    rw [pow_succ 2 (l + 1)]
    linarith [I.w361913]
  · change w113447 K.S (w272303 s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [g₁, I.gram, pow_succ]
    ring

theorem w291401 {K : v479324 A n} (hK : K.w306008) (hD : w508206) {Z₀ : 𝒮 → v936915} {z₀ : 𝒮 → ℝ}
    {I₀ : Finset v642603} (w901225 : ∀ s, DependsOn (Z₀ s) (I₀ : Set v642603)) {N : ℕ} {g : ℝ}
    {s₀ : w456370 A n 𝒮} (h₀ : w620518 K Z₀ z₀ I₀ N g 0 s₀) :
    ∀ l ≤ K.j₀, w620518 K Z₀ z₀ I₀ N g l (w767405 K Z₀ z₀ I₀ s₀ l)
  | 0, _ => h₀
  | l + 1, hl => w922101 hK hD w901225 hl (w291401 hK hD w901225 h₀ l (Nat.le_of_succ_le hl))

theorem w399857 {K : v479324 A n} (hK : K.w306008) (hM : w357589) (hB : w346647) (hR : w035077)
    {Z₀ : 𝒮 → v936915} {z₀ : 𝒮 → ℝ} {I₀ : Finset v642603} (hz₀ : ∀ s, K.w922789 ≤ z₀ s)
    (hS : Fintype.card 𝒮 ≤ K.Q ^ 15 * 2 ^ K.r) {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ}
    {l : ℕ} {s : w456370 A n 𝒮} (hl : l ≤ K.j₀) (I : w620518 K Z₀ z₀ I₀ N g l s) :
    K.w143539 (K.Q ^ 43) s.y ∧ w225675 s.y.w219048 ≤ √2 ^ l * g + 2 ^ l * (2 * K.w485201 60) := by
  have h₄ := w089393 hK hl
  have w175263 := hK.w695891 (i := 42) (j := 43) (by norm_num)
  have w813752 := hK.w695891 (i := 42) (j := 59) (by norm_num)
  have w235543 := hK.w695891 (i := 57) (j := 60) (by norm_num)
  have w810971 := I.w361913
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card (𝒮 ⊕ s.V) ≤ K.Q ^ 60 * 2 ^ K.r := by
    have w127074 : Fintype.card s.V ≤ 2 ^ l * (K.Q ^ 15 * 2 ^ K.r) :=
      I.card.trans (Nat.mul_le_mul_left _ hN)
    have w313712 : K.Q ^ 15 * 2 ^ K.r ≤ 2 ^ l * (K.Q ^ 15 * 2 ^ K.r) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    calc Fintype.card (𝒮 ⊕ s.V) = Fintype.card 𝒮 + Fintype.card s.V := Fintype.card_sum
      _ ≤ 2 ^ (l + 1) * (K.Q ^ 15 * 2 ^ K.r) := by rw [pow_succ]; nlinarith
      _ ≤ 4 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ h₄
      _ = 4 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r :=
        Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)] : 4 * K.Q ^ 57 ≤ K.Q ^ 60)
  have hsize : ∀ α, K.w922789 ≤ Sum.elim z₀ s.z α := by
    rintro (α | α)
    · exact hz₀ α
    · exact I.size α
  have w887369 := ((hB K hK).1 (Sum.elim Z₀ s.Z) (Sum.elim z₀ s.z) 10 I.w024166 hsize hcard
    (by norm_num)).1
  have w254702 := (hR K hK (Sum.elim Z₀ s.Z) s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c w887369 I.rep
    I.rep (by norm_num) (by norm_num) (by linarith)).2.2.1
  have w270717 := hK.w829988 (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left w270717 h2
  have w032394 := I.err
  rw [I.gram] at w254702
  linarith [(abs_sub_le_iff.1 w254702).1]

section Split
variable {K : v479324 A n} {σ : Type} [Fintype σ] [DecidableEq σ] [v190655 σ]

def split (K : v479324 A n) (σ : Type) :
    {l : σ × K.C // l.2 ≠ ∅} ⊕ {l : σ × K.C // ¬l.2 ≠ ∅} ≃ σ × K.C :=
  Equiv.sumCompl fun l : σ × K.C => l.2 ≠ ∅

theorem w674993 (p : σ × K.C → Prop) [DecidablePred p] :
    Fintype.card {l // p l} ≤ Fintype.card σ * 2 ^ K.r := by
  refine (Fintype.card_subtype_le p).trans (le_of_eq ?_)
  simp [Fintype.card_prod, Fintype.card_finset]

theorem w693699 (P : A.w682678) :
    w999350 P fun (α : σ) (x : {l : σ × K.C // ¬l.2 ≠ ∅}) => K.w581994 σ α x.1 := by
  refine Fintype.linearIndependent_iff.2 fun g hg α => ?_
  have h := congrFun hg ⟨(α, ∅), by simp⟩
  have hr : ∀ β, K.w581994 σ β (α, ∅) = if α = β then 1 else 0 := fun β => by
    simp only [v479324.w581994, v479324.row]
    split_ifs <;> simp_all [K.w588876]
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.of_apply, hr] at h
  rw [Finset.sum_eq_single α (fun β _ hβ => by simp [Ne.symm hβ]) (by simp)] at h
  simpa using h

theorem w484415 {τ : Type} [Fintype τ] (e : τ ≃ σ × K.C) (Z : σ × K.C → v936915) :
    w932892 (w060389 1 Z) (v987712 (fun v => v ∘ e.symm) (Z ∘ e)) ((0 : ℕ) * K.π) := by
  have h : ∀ ω, ¬∃ x, w060389 1 Z x ω ≠ v987712 (fun v => v ∘ e.symm) (Z ∘ e) x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [w060389, v987712, w080701.w361524.mpr (one_mem _), Function.comp_apply,
      Equiv.apply_symm_apply]
    first | rfl | simp
  simp only [w932892, Nat.cast_zero, zero_mul]
  exact (w080701.w063112.w030168 h).le

theorem w073934 {τ : Type} [Fintype τ] (e : τ ≃ σ × K.C) :
    w673423 (fun v => v ∘ e.symm) (K.w581994 σ) (fun α => K.w581994 σ α ∘ e) := by
  refine ⟨⟨fun _ _ => rfl, fun u => ⟨u ∘ e, by funext l; simp⟩⟩, fun α v => ?_⟩
  simp only [v489398]
  rw [← Equiv.sum_comp e]
  simp

end Split

end w895936

open w895936 in
theorem w306193 : w986132 := by
  intro hM hRK hB hR hD A n K hK σ _ _ _ Z z I₀ I a y w651147 hcard hdisj w692931 w578199 hrep
  let e := split K σ
  let Z₀ : {l : σ × K.C // l.2 ≠ ∅} → v936915 := fun s => Z s.1
  let z₀ : {l : σ × K.C // l.2 ≠ ∅} → ℝ := fun s => K.v687841 z s.1
  let s₀ : w456370 A n {l : σ × K.C // l.2 ≠ ∅} :=
    ⟨{l : σ × K.C // ¬l.2 ≠ ∅}, σ, inferInstance, inferInstance, inferInstance, inferInstance,
      fun x => Z x.1, fun x => K.v687841 z x.1, fun α => K.w581994 σ α ∘ e, a, y, K.w485201 60, 1, I⟩
  have w886162 : Sum.elim Z₀ s₀.Z = Z ∘ e := by
    funext x
    cases x <;> rfl
  have w629826 : Sum.elim z₀ s₀.z = K.v687841 z ∘ e := by
    funext x
    cases x <;> rfl
  have w140021 : Fintype.card σ * 2 ^ K.r ≤ K.Q ^ 15 * 2 ^ K.r := Nat.mul_le_mul_right _ hcard
  have w901225 : ∀ s, DependsOn (Z₀ s) (I₀ : Set v642603) := by
    rintro ⟨⟨α, c⟩, hc⟩
    exact w692931 α c hc
  have w146002 : w931289 (Sum.elim Z₀ s₀.Z) (Sum.elim z₀ s₀.z) 0 := by
    rw [w886162, w629826]
    exact w439130.E.v973332.w007733 Z (K.v687841 z) 0 w651147 e.toEmbedding
  have w041105 : K.w765278 (Sum.elim Z₀ s₀.Z) s₀.w a y (K.w485201 60) 100 1 := by
    rw [w886162]
    have h := (hRK K hK Z (K.w581994 σ)).carry (Z ∘ e) (fun v => v ∘ e.symm)
      (fun α => K.w581994 σ α ∘ e) 1 a y (K.w485201 60) 100 0 1 w651147.1 (w484415 e Z) (w073934 e)
      (by simpa using hrep)
    simpa using h
  have h₀ : w620518 K Z₀ z₀ I₀ (K.Q ^ 15 * 2 ^ K.r) (w113447 K.S a 0) 0 s₀ :=
    { w024166 := w146002
      size := fun _ => le_max_left _ _
      card := by
        show Fintype.card {l : σ × K.C // ¬l.2 ≠ ∅} ≤ 2 ^ 0 * (K.Q ^ 15 * 2 ^ K.r)
        rw [_root_.pow_zero, one_mul]
        exact (w674993 (K := K) (fun l : σ × K.C => ¬l.2 ≠ ∅)).trans w140021
      w821279 := hdisj
      dep := by
        rintro ⟨⟨α, c⟩, hc⟩
        simp only [not_not] at hc
        subst hc
        exact w578199 α
      frame := w693699
      rep := w041105
      err := by simp [s₀]
      w361913 := by simp [s₀]
      gram := by simp [s₀] }
  refine ⟨fun l => (w767405 K Z₀ z₀ I₀ s₀ l).y, fun l => (v918387 K Z₀ z₀ I₀ (w767405 K Z₀ z₀ I₀ s₀ l)).1,
    fun l => w294346 K Z₀ z₀ I₀ _, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact w399857 hK hM hB hR (fun _ => le_max_left _ _)
    ((w674993 (K := K) (fun l : σ × K.C => l.2 ≠ ∅)).trans w140021) le_rfl hl
    (w291401 hK hD w901225 h₀ l hl)

end w439130.w906888.w682013.v992012
