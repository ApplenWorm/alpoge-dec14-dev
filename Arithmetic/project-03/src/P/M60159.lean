module
public import P.M46938
public import P.M24412
public import P.M90108
public import P.M95083
public import P.M16439
public import P.M44052
public import P.M72997
public import P.M26592
public import P.M38984

@[expose] public section

noncomputable section
namespace w387988.w898504.w169325
open Finset Real NumberField IsDedekindDomain w944816 w735119
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private lemma w214316 {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {g : ℤ} (hg : 0 ≤ g) (a a' : K) :
    v711957 P (Function.update n q (n q + g)) a = v711957 P (Function.update n q (n q + g)) a' ↔
      v711957 P n a = v711957 P n a' ∧ a - a' ∈ w775179 q (n q + g) := by
  have hle : n ≤ Function.update n q (n q + g) := by
    intro q'
    by_cases h : q' = q
    · subst h; simp [hg]
    · simp [Function.update_of_ne h]
  constructor
  · intro h
    refine ⟨w722867.w382510 P hle h, ?_⟩
    have h' := congrFun h q
    rw [w861951 q _ a a' hq] at h'
    simpa using h'
  · rintro ⟨h, h'⟩
    funext q'
    by_cases hq' : q' ∈ P
    · rw [w861951 q' _ a a' hq']
      by_cases w985840 : q' = q
      · subst w985840; simpa using h'
      · have := congrFun h q'
        rw [w861951 q' _ a a' hq'] at this
        simpa [Function.update_of_ne w985840] using this
    · simp [v711957, hq']

private lemma w771333 (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x y : K) :
    w055047 q k x = w055047 q k y ↔ x - y ∈ w775179 q k := by
  constructor
  · intro h
    have hx : x ∈ w055047 q k x := by simp [w055047]
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [w055047, Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (w775179 q k).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (w775179 q k).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this

section Laws
variable {Ω α β : Type}

private lemma w491076 (hL : w003576) (μ : w403676 Ω) (hμ : μ.w249543) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → Bool) :
    0 ≤ μ.w974530 X Y - μ.w974530 X (fun ω => (Y ω, Z ω)) ∧
      μ.w974530 X Y - μ.w974530 X (fun ω => (Y ω, Z ω)) ≤ Real.log 2 := by
  have w557112 : μ.w321621 (fun ω => (Y ω, Z ω)) Y := fun _ _ _ _ h => (Prod.ext_iff.1 h).1
  have h0 := (hL μ X Y (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 w557112
  refine ⟨by linarith, ?_⟩
  have c1 := (hL μ Z Y X hμ).2.2.2.2.2
  have c2 := (hL μ X Y Z hμ).2.2.2.2.2
  have w221939 := w985996.w053731 μ X Z Y
  have hn := (hL μ Z (fun ω => (Y ω, X ω)) X hμ).1
  have w512847 := (hL μ Z Y Y hμ).2.1
  have w463900 := (hL μ Z Y Y hμ).2.2.1
  have key : ∀ s : Finset Bool, Real.log (#s : ℝ) ≤ Real.log 2 := by
    intro s
    have hc : (#s : ℝ) ≤ 2 := by
      have : #s ≤ #(univ : Finset Bool) := card_le_card (subset_univ _)
      simp only [card_univ, Fintype.card_bool] at this
      exact_mod_cast this
    rcases (Nat.cast_nonneg (α := ℝ) #s).lt_or_eq with h | h
    · exact Real.log_le_log h hc
    · rw [← h, Real.log_zero]; exact Real.log_nonneg (by norm_num)
  have w203211 := w463900.trans (key _)
  have e : μ.w974530 X Y - μ.w974530 X (fun ω => (Y ω, Z ω)) =
      μ.w974530 Z Y - μ.w974530 Z (fun ω => (Y ω, X ω)) := by linarith
  rw [e]
  linarith

def w162263 (t : Finset Ω) (ω : Ω) : Bool := decide (ω ∈ t)

private lemma w709285 (s t u : Finset Ω) (w082701 : t ⊆ s) (hu : ∀ ω, ω ∈ u ↔ ω ∈ s ∧ ω ∉ t) (X : Ω → α)
    (Y : Ω → β) :
    (#t / #s : ℝ) * (w403676.v656763 t).w974530 X Y + (#u / #s : ℝ) * (w403676.v656763 u).w974530 X Y =
      (w403676.v656763 s).w974530 X (fun ω => (Y ω, w162263 t ω)) := by
  have hu' : u = s \ t := by ext ω; simp [hu]
  subst hu'
  exact (w386341.w783005 s t w082701 X Y).symm

end Laws

omit [Field K] [NumberField K] in
private lemma w785788 {α β : Type} (A₁ B C : Finset K) (hA : A₁.Nonempty) (hC : C.Nonempty) (X : K → α)
    (Y : K → β) :
    (w403676.v656763 (A₁ ×ˢ B ×ˢ C)).w974530 (fun ω => X ω.2.1) (fun ω => Y ω.2.1) =
      (w403676.v656763 B).w974530 X Y := by
  refine w099631.w282982 _ _ _ _ _ _ fun E => ?_
  rw [w099631.w693795, w099631.w693795]
  have hA' : (#A₁ : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hC' : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  have hcard : #((A₁ ×ˢ B ×ˢ C).filter fun ω => E (X ω.2.1, Y ω.2.1)) =
      #A₁ * (#(B.filter fun b => E (X b, Y b)) * #C) := by
    rw [show (A₁ ×ˢ B ×ˢ C).filter (fun ω => E (X ω.2.1, Y ω.2.1)) =
      A₁ ×ˢ ((B.filter fun b => E (X b, Y b)) ×ˢ C) by ext ω; simp only [mem_filter, mem_product]; tauto]
    simp [card_product]
  rw [hcard, card_product, card_product]
  push_cast
  field_simp


theorem w897213 (hE : w003576) {ε κ κ₂ : ℝ} (hε : 0 < ε) (hκ₂ : 0 < κ₂) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : v750023 K}
    (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.w587621 P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (x₀ : (HeightOneSpectrum (𝓞 K) → Set K) → Set K)
    (hx₀ : κ₂ * #σ.A' ≤ #(σ.A'.filter fun a => w055047 q (σ.n q + lift Δ) a = x₀ (v711957 P σ.n a))) :
    (σ.v008408 B C).w974530 (fun ω => w055047 q (σ.n q + lift Δ) ω.2.1) (fun ω => v711957 P σ.n ω.2.1) ≤
      2 * Real.log 2 / (ε * κ₂) := by
  have w573381 := hst.1
  have hA' : σ.A'.Nonempty := w573381.2.1
  have hg : 0 ≤ lift Δ := by simp only [lift, w364845]; omega
  set g := lift Δ with w799495
  set A₁ := σ.A'.filter fun a => w055047 q (σ.n q + g) a = x₀ (v711957 P σ.n a) with hA₁
  set n' := Function.update σ.n q (σ.n q + g) with hn'
  have hnn : σ.n ≤ n' := by
    intro q'
    by_cases h : q' = q
    · subst h; simp [hn', hg]
    · simp [hn', Function.update_of_ne h]
  have w301569 : (0 : ℝ) < #σ.A' := by exact_mod_cast hA'.card_pos
  have w790240 : A₁.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #A₁ := lt_of_lt_of_le (mul_pos hκ₂ w301569) hx₀
    exact_mod_cast this
  have w424931 := w722867.w629016 P A C σ w573381 (filter_subset _ _) w790240 hnn
  have hnc := hst.2.2.2 ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
  set s := σ.A' ×ˢ B ×ˢ C with hs
  set t := A₁ ×ˢ B ×ˢ C with ht
  have w082701 : t ⊆ s := product_subset_product (filter_subset _ _) subset_rfl
  set u := (σ.A' \ A₁) ×ˢ B ×ˢ C with hu
  have hu' : ∀ ω, ω ∈ u ↔ ω ∈ s ∧ ω ∉ t := by
    intro ω
    simp only [hs, ht, hu, mem_sdiff, mem_product]
    tauto
  have hB' : (#B : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  have hC' : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  have w872062 : (#σ.A' : ℝ) ≠ 0 := w301569.ne'
  have w436753 : (#t / #s : ℝ) = #A₁ / #σ.A' := by
    rw [hs, ht, card_product, card_product, card_product, card_product]
    push_cast
    field_simp
  have w875397 : (#u / #s : ℝ) = #(σ.A' \ A₁) / #σ.A' := by
    rw [hs, hu, card_product, card_product, card_product, card_product]
    push_cast
    field_simp
  have hμ : (w403676.v656763 s).w249543 := w652534.w656302 (hA'.product (hB.product hC))
  have hμt : (w403676.v656763 t).w249543 := w652534.w656302 (w790240.product (hB.product hC))
  have w499633 : ∀ {α β : Type} (X : K × K × K → α) (Y : K × K × K → β),
      (#A₁ / #σ.A' : ℝ) * (w403676.v656763 t).w974530 X Y +
        (#(σ.A' \ A₁) / #σ.A' : ℝ) * (w403676.v656763 ((σ.A' \ A₁) ×ˢ B ×ˢ C)).w974530 X Y =
      (w403676.v656763 s).w974530 X (fun ω => (Y ω, w162263 t ω)) := by
    intro α β X Y
    rw [← w709285 s t u w082701 hu' X Y, w436753, w875397]
  have hres : ∀ a ∈ A₁, ∀ a' ∈ A₁, v711957 P σ.n a = v711957 P σ.n a' → v711957 P n' a = v711957 P n' a' := by
    intro a ha a' ha' h
    rw [hn', w214316 σ.n hq hg]
    refine ⟨h, ?_⟩
    have h1 := (mem_filter.1 ha).2
    have h2 := (mem_filter.1 ha').2
    rw [← w771333, h1, h2, h]
  have w557112 : ∀ {γ : Type} (S : K × K × K → γ),
      (w403676.v656763 t).w974530 (fun ω => ω.1) (fun ω => (S ω, v711957 P n' ω.1)) =
        (w403676.v656763 t).w974530 (fun ω => ω.1) (fun ω => (S ω, v711957 P σ.n ω.1)) := by
    intro γ S
    refine w985996.w651252 hE hμt _ _ _ ?_ ?_
    · intro ω hω ω' w399353 h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, w722867.w382510 P hnn h.2⟩
    · intro ω hω ω' w399353 h
      simp only [Prod.mk.injEq] at h ⊢
      have h1 : ω.1 ∈ A₁ := (mem_product.1 hω).1
      have h2 : ω'.1 ∈ A₁ := (mem_product.1 w399353).1
      exact ⟨h.1, hres _ h1 _ h2 h.2⟩
  have hdet' : (w403676.v656763 t).w974530 (fun ω => ω.1) (fun ω => v711957 P n' ω.1) =
      (w403676.v656763 t).w974530 (fun ω => ω.1) (fun ω => v711957 P σ.n ω.1) := by
    refine w985996.w651252 hE hμt _ _ _ ?_ ?_
    · intro ω hω ω' w399353 h
      exact w722867.w382510 P hnn h
    · intro ω hω ω' w399353 h
      exact hres _ (mem_product.1 hω).1 _ (mem_product.1 w399353).1 h
  have w128125 : σ.w630835 P B C - v750023.v463997 σ ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
      (v750023.w630835 P B C) =
      ((w403676.v656763 s).w974530 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)) -
        (w403676.v656763 s).w974530 (fun ω => ω.1)
          (fun ω => ((ω.1 + ω.2.1, v711957 P σ.n ω.1), w162263 t ω))) +
      ((w403676.v656763 s).w974530 (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) -
        (w403676.v656763 s).w974530 (fun ω => ω.2.2)
          (fun ω => ((ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2), w162263 t ω))) := by
    rw [← w499633, ← w499633]
    simp only [v750023.v463997, v750023.w630835, v750023.v008408]
    rw [w557112 (fun ω => ω.1 + ω.2.1)]
    ring
  have hb1 := w491076 hE _ hμ (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)) (w162263 t)
  have hb2 := w491076 hE _ hμ (fun ω => ω.2.2)
    (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) (w162263 t)
  have w169087 := w725692.w559271 P A B C σ _ _ ε hε.le w424931 hnc (by rw [w128125]; linarith)
  rw [w128125] at w169087
  set t₁ : ℝ := #A₁ / #σ.A' with ht₁
  set t₂ : ℝ := #(σ.A' \ A₁) / #σ.A' with ht₂
  have w849384 : σ.w250974 P B C - v750023.v463997 σ ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
      (v750023.w250974 P B C) =
      ((w403676.v656763 s).w974530 (fun ω => ω.1) (fun ω => v711957 P σ.n ω.1) -
        (w403676.v656763 s).w974530 (fun ω => ω.1) (fun ω => (v711957 P σ.n ω.1, w162263 t ω))) +
      ((w403676.v656763 s).w974530 (fun ω => ω.2.1) (fun ω => v711957 P σ.n ω.2.1) -
        (t₁ * (w403676.v656763 t).w974530 (fun ω => ω.2.1) (fun ω => v711957 P n' ω.2.1) +
          t₂ * (w403676.v656763 u).w974530 (fun ω => ω.2.1) (fun ω => v711957 P σ.n ω.2.1))) +
      ((w403676.v656763 s).w974530 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) -
        (w403676.v656763 s).w974530 (fun ω => ω.1) (fun ω => (Quotient.mk σ.lam ω.1, w162263 t ω))) +
      ((w403676.v656763 s).w974530 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) -
        (w403676.v656763 s).w974530 (fun ω => ω.2.2) (fun ω => (Quotient.mk σ.mu ω.2.2, w162263 t ω))) +
      ((w403676.v656763 s).w974530 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
        (w403676.v656763 s).w974530 (fun ω => ω.1 * ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), w162263 t ω))) := by
    rw [← w499633, ← w499633, ← w499633, ← w499633]
    simp only [v750023.v463997, v750023.w250974, v750023.v008408]
    rw [hdet']
    ring
  have hc1 := w491076 hE _ hμ (fun ω => ω.1) (fun ω => v711957 P σ.n ω.1) (w162263 t)
  have hc3 := w491076 hE _ hμ (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) (w162263 t)
  have w148024 := w491076 hE _ hμ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (w162263 t)
  have w377287 := w491076 hE _ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) (w162263 t)
  have w614805 := w785788 σ.A' B C hA' hC (fun b => b) (fun b => v711957 P σ.n b)
  have w967521 := w785788 A₁ B C w790240 hC (fun b => b) (fun b => v711957 P n' b)
  have w239445 := w785788 σ.A' B C hA' hC (fun b => w055047 q (σ.n q + g) b) (fun b => v711957 P σ.n b)
  have w323761 : t₂ * (w403676.v656763 u).w974530 (fun ω => ω.2.1) (fun ω => v711957 P σ.n ω.2.1) =
      t₂ * (w403676.v656763 B).w974530 (fun b => b) (fun b => v711957 P σ.n b) := by
    rcases (σ.A' \ A₁).eq_empty_or_nonempty with he | w713276
    · simp [ht₂, he]
    · rw [w785788 (σ.A' \ A₁) B C w713276 hC (fun b => b) (fun b => v711957 P σ.n b)]
  have hμB : (w403676.v656763 B).w249543 := w652534.w656302 hB
  have w121906 : (w403676.v656763 B).w974530 (fun b => b) (fun b => v711957 P σ.n b) -
      (w403676.v656763 B).w974530 (fun b => b) (fun b => v711957 P n' b) =
      (w403676.v656763 B).w974530 (fun b => w055047 q (σ.n q + g) b) (fun b => v711957 P σ.n b) := by
    have c1 := (hE (w403676.v656763 B) (fun b => b) (fun b => v711957 P σ.n b) (fun b => w055047 q (σ.n q + g) b)
      hμB).2.2.2.2.2
    have c2 := (hE (w403676.v656763 B) (fun b => w055047 q (σ.n q + g) b) (fun b => v711957 P σ.n b) (fun b => b)
      hμB).2.2.2.2.2
    have z := (hE (w403676.v656763 B) (fun b => w055047 q (σ.n q + g) b) (fun b => (v711957 P σ.n b, b))
      (fun b => w055047 q (σ.n q + g) b) hμB).2.2.2.2.1 (fun _ _ _ _ h => by
        have h2 := (Prod.ext_iff.1 h).2
        simp only at h2 ⊢
        rw [h2])
    have w169351 := w985996.w053731 (w403676.v656763 B) (fun b => b) (fun b => w055047 q (σ.n q + g) b)
      (fun b => v711957 P σ.n b)
    have cg : (w403676.v656763 B).w974530 (fun b => b) (fun b => (v711957 P σ.n b, w055047 q (σ.n q + g) b)) =
        (w403676.v656763 B).w974530 (fun b => b) (fun b => v711957 P n' b) := by
      refine w985996.w651252 hE hμB _ _ _ ?_ ?_
      · intro b _ b' _ h
        simp only [Prod.mk.injEq] at h
        rw [hn', w214316 σ.n hq hg]
        exact ⟨h.1, (w771333 q _ b b').1 h.2⟩
      · intro b _ b' _ h
        simp only at h
        rw [hn', w214316 σ.n hq hg] at h
        simp only [Prod.mk.injEq]
        exact ⟨h.1, (w771333 q _ b b').2 h.2⟩
    linarith
  have w750987 : t₁ + t₂ = 1 := by
    rw [ht₁, ht₂, ← add_div, div_eq_one_iff_eq w872062]
    have := card_sdiff_add_card_eq_card (filter_subset (fun a => w055047 q (σ.n q + g) a = x₀ (v711957 P σ.n a)) σ.A')
    rw [← hA₁] at this
    exact_mod_cast (by omega : #A₁ + #(σ.A' \ A₁) = #σ.A')
  have w152520 := (hE (w403676.v656763 B) (fun b => w055047 q (σ.n q + g) b) (fun b => v711957 P σ.n b)
    (fun b => b) hμB).1
  have w038255 : κ₂ ≤ t₁ := by rw [ht₁, le_div_iff₀ w301569]; exact hx₀
  show (w403676.v656763 s).w974530 (fun ω => w055047 q (σ.n q + g) ω.2.1) (fun ω => v711957 P σ.n ω.2.1) ≤ _
  rw [w239445]
  rw [w849384, w323761, w967521, w614805] at w169087
  rw [le_div_iff₀ (mul_pos hε hκ₂)]
  set H := (w403676.v656763 B).w974530 (fun b => w055047 q (σ.n q + g) b) (fun b => v711957 P σ.n b)
  have w220495 : t₁ * H ≤ (w403676.v656763 B).w974530 (fun b => b) (fun b => v711957 P σ.n b) -
      (t₁ * (w403676.v656763 B).w974530 (fun b => b) (fun b => v711957 P n' b) +
        t₂ * (w403676.v656763 B).w974530 (fun b => b) (fun b => v711957 P σ.n b)) := by
    have : t₂ = 1 - t₁ := by linarith
    rw [this, ← w121906]
    ring_nf
    linarith
  have w869427 : κ₂ * H ≤ t₁ * H := mul_le_mul_of_nonneg_right w038255 w152520
  nlinarith [hc1.1, hc3.1, w148024.1, w377287.1, hb1.2, hb2.2]

end w387988.w898504.w169325
