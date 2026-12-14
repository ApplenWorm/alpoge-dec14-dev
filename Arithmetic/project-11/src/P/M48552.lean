import P.M40001
import P.M05112
import P.M26491
import P.M50092
import P.M30371

noncomputable section

namespace w403962.w487073

open w357961 w357961.w560388.w846893 NumberField Module _root_.w351061 Height

private theorem w114444 {F φ : Type} [Field F] [NumberField F]
    [Finite φ] (x : φ → F) (hx : ∀ f, x f ≠ 0) (b : FinitePlace F → φ) :
    (Function.support fun w : FinitePlace F ↦ Real.log (w (x (b w)))).Finite := by
  refine (Set.finite_iUnion (f := fun f ↦ Function.mulSupport fun w : FinitePlace F ↦ w (x f))
    fun f ↦ FinitePlace.hasFiniteMulSupport (hx f)).subset fun w hw ↦ Set.mem_iUnion.2 ⟨b w, ?_⟩
  rw [Function.mem_support] at hw
  rw [Function.mem_mulSupport]
  intro h1
  exact hw (by rw [h1, Real.log_one])

theorem w833399 {F φ : Type} [Field F] [NumberField F] [Finite φ]
    (x y : φ → F) (hx : ∀ f, x f ≠ 0) (hy : ∀ f, y f ≠ 0) (m k : ℕ) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) :
    w136331 (fun f ↦ x f ^ m * y f ^ k) a b = m * w136331 x a b + k * w136331 y a b := by
  have key (r t : ℝ) (hr : r ≠ 0) (ht : t ≠ 0) :
      Real.log (r ^ m * t ^ k) = m * Real.log r + k * Real.log t := by
    rw [Real.log_mul (pow_ne_zero _ hr) (pow_ne_zero _ ht), Real.log_pow, Real.log_pow]
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v) ^ m * y (a v) ^ k)) =
      m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v))) +
        k * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (y (a v))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_mul, map_pow, map_pow, key _ _ (InfinitePlace.pos_iff.2 (hx _)).ne'
      (InfinitePlace.pos_iff.2 (hy _)).ne']
    ring
  have hs (z : φ → F) (c : ℝ) (hz : ∀ f, z f ≠ 0) :
      (Function.support fun w : FinitePlace F ↦ c * Real.log (w (z (b w)))).Finite :=
    (w114444 z hz b).subset fun w hw ↦ by
      rw [Function.mem_support] at hw ⊢
      exact right_ne_zero_of_mul hw
  have e2 : ∑ᶠ w : FinitePlace F, Real.log (w (x (b w) ^ m * y (b w) ^ k)) =
      m * ∑ᶠ w : FinitePlace F, Real.log (w (x (b w))) +
        k * ∑ᶠ w : FinitePlace F, Real.log (w (y (b w))) := by
    rw [mul_finsum, mul_finsum, ← finsum_add_distrib (hs x m hx) (hs y k hy)]
    refine finsum_congr fun w ↦ ?_
    rw [map_mul, map_pow, map_pow, key _ _ (FinitePlace.pos_iff.2 (hx _)).ne'
      (FinitePlace.pos_iff.2 (hy _)).ne']
  simp only [w136331]
  rw [e1, e2]
  ring

theorem w718277 (family : w957938.w138391)
    (product : w247065 fun _ ↦ True) (γ Φ B : Type) [Finite γ] [Finite Φ] [Finite B]
    (s : ℕ) (𝓜 : w759676.w972680 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hI : w472808 𝓜 I) (hI' : w402444 𝓜 I) (n k : ℕ) (hn : 0 < n) (C : ℝ) :
    ∃ e : ℕ, ∀ (𝒞 : Set (w241067 Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite →
      w787351 𝓜 I 𝒞 l D n k p₀ →
      ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
          ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
            (a : InfinitePlace F → w241067 Φ B s) (b : FinitePlace F → w241067 Φ B s),
            1 + Real.log |(discr F : ℝ)| ≤ ρ * J → w215010 I c →
            (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
            (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) →
            w002467 c t 𝓜.dl ≠ 0 → w678977 c t ϑ 𝓜.W = 0 →
            (∀ f, w002467 c t 𝓜.dl * v f = w678977 c t ϑ (𝓜.el f)) →
            (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).w719260 𝓜 v u i) ≤ 1) →
            (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).w719260 𝓜 v u i) ≤ 1) →
            d * J ≤ w136331 (fun κ : w241067 Φ B s ↦ κ.w464261 𝓜 l D v u) a b →
            w764877 e (r * J) t := by
  have := Fintype.ofFinite γ
  have := Fintype.ofFinite Φ
  have := Fintype.ofFinite B
  obtain ⟨D', hD'⟩ := family γ Φ B s 𝓜 I hI hI' n hn
  set w857491 : ℕ := ⌈(D' : ℝ) * Fintype.card Φ * max C 0⌉₊ + 1 with w869997
  obtain ⟨e, he⟩ := hD' k w857491
  refine ⟨e, fun 𝒞 l D p₀ d C' h𝒞 w694793 r hr ↦ ?_⟩
  have : Fintype 𝒞 := h𝒞.fintype
  obtain ⟨𝒜, w553300, w819823, w462405⟩ :=
    w713136 γ Φ B s 𝓜 𝒞 (fun f ↦ { f.1 with N := w857491 * f.1.N }) (w857491 * l) (w857491 * D + D')
  have w070144 : 𝒜.w026080 I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, w686030, w595275, hR₀⟩ := w694793 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, w795580, w640775, hA⟩ :=
      he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ w686030 w595275
    have hR (i : Fin m) (f : 𝒞) : ∃ R, R ∈ w271546 p _ _ 1 e ∧
        w241067.w042895 𝓜 { f.1 with N := w857491 * f.1.N } (w857491 * l) (w857491 * D + D') p n c (Q i) R := by
      obtain ⟨R₀, w377669, w741944⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ w377669 w741944
    choose R w924505 w897961 using hR
    refine ⟨m, Q, A, R, h, hh, w795580, w640775, fun i ↦ ⟨w846893.w282860 (hA i).1 ?_,
      fun f ↦ ⟨w846893.w282860 (w924505 i f) ?_,
        w819823 p n c f (Q i) (R i f) (w897961 i f)⟩⟩⟩ <;>
      exact Nat.cast_le.2 (le_max_left _ _)
  obtain ⟨ρ, hρ, w857340⟩ := product γ (Fin s) Bool (v298554 Φ s) 𝒞 𝒜 I n (max e p₀) e d trivial hn
    (w553300 I hI) w070144 1 one_pos (max (max C C') 0) r hr
  refine ⟨ρ, hρ, ?_⟩
  intro F _ _ hd J c t ϑ v u a b hdisc hc hcg w370961 w573381 hu hdl hW w298783 ha hb horder
  have w513829 : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    have h3 : 0 < ρ * J := by linarith
    exact (pos_of_mul_pos_right h3 hρ.le).le
  have w579870 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, w432456, -, -⟩ := hI F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW w298783
  have w961853 (g : Φ) : v g ≠ 0 := fun h0 ↦ by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have w176204 (κ : w241067 Φ B s) (l₀ D₀ : ℕ) : κ.w464261 𝓜 l₀ D₀ v u ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (w961853 _)) (pow_ne_zero _ (w961853 _))) (Units.ne_zero _)
  obtain ⟨hD0, w547309, hz, hβ⟩ := w462405 F c t ϑ v u hdl hW w298783
  have hle (x : ℝ) (hx : x ≤ max (max C C') 0) : x * J ≤ max (max C C') 0 * J :=
    mul_le_mul_of_nonneg_right hx w513829
  let a' : InfinitePlace F → 𝒞 := fun w ↦ ⟨a w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w ↦ ⟨b w, (hb w).1⟩
  have w990265 : (fun f : 𝒞 ↦ w678977 c (Sum.elim t fun j ↦ (u j : F)) ϑ (𝒜.β f) /
      w002467 c (Sum.elim t fun j ↦ (u j : F)) 𝒜.D) =
      fun f : 𝒞 ↦ f.1.w464261 𝓜 l D v u ^ w857491 * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [w241067.w464261, Units.val_pow_eq_pow_val]
    ring
  have hsum := w833399 (fun f : 𝒞 ↦ f.1.w464261 𝓜 l D v u) (fun f : 𝒞 ↦ v f.1.top)
    (fun f ↦ w176204 _ _ _) (fun f ↦ w961853 _) w857491 D' a' b'
  have hS : w136331 (fun f : 𝒞 ↦ f.1.w464261 𝓜 l D v u) a' b' =
      w136331 (fun κ : w241067 Φ B s ↦ κ.w464261 𝓜 l D v u) a b := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ w136331 (fun f : 𝒞 ↦ v f.1.top) a' b' := by
    have := w262670.w985851 v w961853 (fun w ↦ (a w).top) (fun w ↦ (b w).top)
    change -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) *
      Real.log (w (v (a w).top)) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ Fintype.card Φ * (d * (max C 0 * J)) := by
    have hg (g : Φ) : logHeight₁ (v g) ≤ d * (max C 0 * J) := by
      have h1 := w573381 g
      rw [w351061.ht, hd, div_le_iff₀ w579870] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) w513829
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 w579870.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) :=
          Finset.sum_le_sum fun g _ ↦ hg g
      _ = Fintype.card Φ * (d * (max C 0 * J)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w683248 : (D' : ℝ) * Fintype.card Φ * max C 0 + 1 ≤ w857491 := by
    rw [w869997]; push_cast; linarith [Nat.le_ceil ((D' : ℝ) * Fintype.card Φ * max C 0)]
  have w472461 : 1 * J ≤ w136331 (fun f : 𝒞 ↦ w678977 c (Sum.elim t fun j ↦ (u j : F)) ϑ
      (𝒜.β f) / w002467 c (Sum.elim t fun j ↦ (u j : F)) 𝒜.D) a' b' := by
    rw [w990265, hsum, hS]
    have w213934 : 0 ≤ (d : ℝ) * J := mul_nonneg w579870.le w513829
    have h1 : (w857491 : ℝ) * (d * J) ≤
        w857491 * w136331 (fun κ : w241067 Φ B s ↦ κ.w464261 𝓜 l D v u) a b :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * w136331 (fun f : 𝒞 ↦ v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ w857491 * (d * J) :=
      mul_le_mul_of_nonneg_right w683248 w213934
    have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast (show 0 < d by exact_mod_cast w579870)
    have h5 : J ≤ d * J := le_mul_of_one_le_left w513829 w110546
    linarith
  exact w857340 F hd J c (Sum.elim t fun j ↦ (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i ↦ match i with
      | .inl i => by
        change ht (t i) ≤ _
        rw [← w432456 i]
        exact (w573381 _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (w370961.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 w547309
    (fun f h0 ↦ w176204 _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i ↦ by rw [hz (b' w) i]; exact (hb w).2 i)
    (fun w i ↦ by rw [hz (a' w) i]; exact (ha w).2 i) w472461

end w403962.w487073

end
