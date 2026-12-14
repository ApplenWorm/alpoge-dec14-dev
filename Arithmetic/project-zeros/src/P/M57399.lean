module

public import P.M63279
public import P.M23067
public import P.M00916
public import P.M67785
public import P.M27969
public import P.M59365
public import P.M00115
public import P.M77347
public import P.M11666

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.v468098.v717220

namespace w417854

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

def w091142 {w : w178017} {sc : w816080} {a : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0} {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ}
    [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] (ζ' : ∀ i, w551197 w sc (q' i) (a (Sum.inr i))) :
    ∀ α, α ∈ w014484 σ₁ σ₀ → w551197 w sc (w313276 q q' α) (a α)
  | Sum.inl _, h => absurd h (by simp [w014484])
  | Sum.inr i, _ => ζ' i

theorem w556949 (f : σ₁ ⊕ σ₀ → ℝ) : ∑ α ∈ w014484 σ₁ σ₀, f α = ∑ i : σ₀, f (Sum.inr i) := by
  simp [w014484, Finset.sum_filter, Fintype.sum_sum_type]

theorem w341961 (N : ℕ) (f : σ₁ ⊕ σ₀ → ℝ) :
    ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ w014484 σ₁ σ₀}, f k.1.1 = N * ∑ i : σ₀, f (Sum.inr i) := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun k : (σ₁ ⊕ σ₀) × Fin N => k.1 ∈ w014484 σ₁ σ₀) (by simp)
    (fun k => f k.1)]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [w014484, Finset.mul_sum]

theorem w570712 (N : ℕ) (q w856897 : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (w856897 α)]
    (hle : ∀ i, (w856897 (Sum.inr i) : ℝ) ≤ q (Sum.inr i)) :
    Real.log (Fintype.card (w546849 N (w014484 σ₁ σ₀) q w856897)) ≤
      2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) := by
  have hpos : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have w840753 : ∀ α, (0 : ℝ) < w856897 α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (w856897 α))
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (fun k _ => by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul]; exact (mul_pos (hpos _) (w840753 _)).ne')]
  calc ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ w014484 σ₁ σ₀},
        Real.log (Fintype.card (ZMod (q k.1.1) × ZMod (w856897 k.1.1)) : ℝ)
      ≤ ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ w014484 σ₁ σ₀}, 2 * Real.log (q k.1.1) := by
        refine Finset.sum_le_sum fun k _ => ?_
        obtain ⟨⟨α, l⟩, hα⟩ := k
        rcases α with i | i
        · simp [w014484] at hα
        · rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
            Real.log_mul (hpos _).ne' (w840753 _).ne']
          have := Real.log_le_log (w840753 _) (hle i)
          simp only
          linarith
    _ = 2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) := by
        rw [w341961 N (fun α => 2 * Real.log (q α)), ← Finset.mul_sum]
        ring

variable {N : ℕ} {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ} [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]

theorem w128976 (i : σ₁) (l : Fin N) (x : ZMod (q (Sum.inl i))) :
    (((x.val : ℕ) : ZMod (w686745 N (w014484 σ₁ σ₀) q (w313276 q q') (Sum.inl i, l)))).val = x.val := by
  have hB : w686745 N (w014484 σ₁ σ₀) q (w313276 q q') (Sum.inl i, l) = q (Sum.inl i) := by simp [w686745, w014484]
  rw [ZMod.val_natCast, hB]
  exact Nat.mod_eq_of_lt (ZMod.val_lt x)

theorem w279046 {Δ : Type} {σ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ} (d : Δ) :
    Function.Bijective fun B : (∀ k, ZMod (Q k)) => w603319 t B d := by
  refine ⟨fun B B' h => ?_, fun B => ⟨fun k => B k - ((t d k : ℤ) : ZMod (Q k)), ?_⟩⟩
  · funext k
    have := congrFun h k
    simpa [w603319] using this
  · funext k
    simp [w603319]

theorem w104786 {Δ : Type} (t : Δ → σ₁ × Fin N → ℤ)
    (p : (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) (d : Δ) :
    w463641 N q q' (w603319 t p.1 d, p.2) = w603319 (w282623 t) (w463641 N q q' p) d := by
  funext k
  rcases k with ⟨i | i, l⟩
  · have hB : w686745 N (w014484 σ₁ σ₀) q (w313276 q q') (Sum.inl i, l) ∣ q (Sum.inl i) := by
      simp [w686745, w014484]
    simp only [w463641, w603319, w282623, ZMod.natCast_val]
    rw [ZMod.cast_add hB, ZMod.cast_intCast hB]
  · simp [w463641, w603319, w282623]

end w417854

theorem w833195 (hH : w416668) : ∃ c : ℕ, ∀ (w : w178017), w595660 w.A →
    ∀ (sc : w816080) (g : w566519) (S z : ℝ), w698470 c sc g S z →
    ∀ (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] (N : ℕ)
      (a : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0) (q Ω : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.w514595 sc (q α) (a α)) (M : σ₁ ⊕ σ₀ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.w514595 sc Q (a α))) →
    ∀ (q' : σ₀ → ℕ) [∀ i, NeZero (q' i)],
      (∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' i) → (∀ i, (q' i : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q (Sum.inr i)) →
    ∀ (ζ' : ∀ i, w551197 w sc (q' i) (a (Sum.inr i))),
      (∀ i (X : w131897 → ZMod (q' i)), w369767 X →
        |w225675 ((ζ' i).Y X) ^ 2 - w081091 sc.n (a (Sum.inr i)) (a (Sum.inr i))| ≤ 1 / sc.T) →
    ∀ (y : w889322 w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : w131897 → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1), w369767 X → w.v090508 (y.Y X) R D o ∧
        dist (y.Y X) (w.w300709 N J fun k ω => X ω k) ≤
          ε * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (w413510 S₁ w480636 : ℝ), w142918 w413510 S₁ w480636 →
      2 * R + S ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T ≤ S₁ →
      1 ≤ g.β * sc.T →
      D - N * ∑ i : σ₀, w942090 sc.n (a (Sum.inr i)) *
          (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) ≤ w413510 / 10 ^ 9 →
    ∃ (w856897 : σ₁ ⊕ σ₀ → ℕ) (_ : ∀ α, NeZero (w856897 α)) (y' : w889322 w (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1)))),
      y' = w505920 N q q' w856897 y (S ^ 10).toNNReal ∧
      w623087 y' (w889322.v361912 fun k : σ₁ × Fin N => (J (Sum.inl k.1)).tow889322)
        ((ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ)) ∧
      v542217 y' (2 * R + S ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T + w480636)
        (D - N * ∑ i : σ₀, w942090 sc.n (a (Sum.inr i)) *
            (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) +
          ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) +
          S₁ ^ 6 * Real.log w413510)
        (o + 2 / sc.T + 2 * w480636) ∧
      (∀ w943200 Λ em : ℝ, v974137 y w943200 Λ em → 2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) ≤ w943200 →
        v974137 y' w943200 (Λ + 2 * S ^ 10) em) ∧
      (∀ {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (ξ : w889322 w (∀ k, ZMod (Q k))) (δ : ℝ),
        Le w481745 ξ y δ → Le w961946 ξ y' δ) ∧
      (∀ {Δ : Type} [Fintype Δ] (ζ : w889322 w Δ) (t : Δ → σ₁ × Fin N → ℤ) (δ : ℝ),
        Le (w603319 (w282623 t)) y ζ δ → Le (w603319 t) y' ζ δ) := by
  obtain ⟨c, hc⟩ := w493386 hH
  refine ⟨c, ?_⟩
  intro w hw sc g S z w160648 σ₁ σ₀ _ _ _ _ N a q Ω _ hF J M w780477 w260099 w365556 q' _ w566095 w402867 ζ' hζ' y R D o ε hy
    hR1 hRT hD0 w432260 w116903 w567661 hε0 w316566 w413510 S₁ w480636 hr hS₁ w813904 w612204
  obtain ⟨w856897, w815254, -, w924071, -, w046396⟩ := hc w hw sc g S z w160648 (σ₁ ⊕ σ₀) N a q Ω hF J M w780477 w260099 w365556
    (w014484 σ₁ σ₀) (w313276 q q')
    (by
      rintro (i | i) hi
      · simp [w014484] at hi
      · simpa [w313276] using w566095 i)
    (by
      rintro (i | i) hi
      · simp [w014484] at hi
      · simpa [w313276] using w402867 i)
    (w417854.w091142 ζ')
    (by
      rintro (i | i) hi X hX
      · simp [w014484] at hi
      · exact hζ' i X hX)
    y R D o ε hy hR1 hRT hD0 w432260 w116903 w567661 hε0 w316566
  have hS0 : 0 ≤ S := by linarith [w160648.w297860, w160648.w687568]
  have hρ : (((S ^ 10).toNNReal : ℝ≥0) : ℝ) = S ^ 10 := Real.coe_toNNReal _ (pow_nonneg hS0 10)
  have w881833 : ∑ α ∈ w014484 σ₁ σ₀, w942090 sc.n (a α) *
        (Real.log (q α) - Real.log (w313276 q q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) =
      ∑ i : σ₀, w942090 sc.n (a (Sum.inr i)) *
        (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) :=
    w417854.w556949 _
  refine ⟨w856897, w815254, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    have w595136 : w623087 (w918634 N (w014484 σ₁ σ₀) q (w313276 q q') w856897 y (S ^ 10).toNNReal) _ _ :=
      fun Z w512847 => (w046396 Z w512847).1
    have h1 := w623087.push (w623087.v663963 (w105186 N q q') w595136) X hX
    have h2 := w032252.w617832 N q q'
      (fun k => (w417854.w091142 ζ' k.1.1 k.2).tow889322) (fun α => (J α).tow889322) X hX
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := add_zero _
  · have w221876 : v542217 (w918634 N (w014484 σ₁ σ₀) q (w313276 q q') w856897 y (S ^ 10).toNNReal) _ _ _ :=
      fun Z w512847 => (w046396 Z w512847).2
    rw [w881833] at w221876
    exact w091555 hr hS₁ w612204 (w272972 (w105186 N q q') w221876)
  · intro w943200 Λ em hm w898539
    have hle : ∀ i, (w856897 (Sum.inr i) : ℝ) ≤ q (Sum.inr i) := by
      intro i
      have h := w924071 (Sum.inr i) (by simp [w014484])
      have h1 : (1 : ℝ) ≤ ((w313276 q q' (Sum.inr i) : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
      have h2 : (1 : ℝ) ≤ (g.β * sc.T) ^ (2 * c) := one_le_pow₀ w813904
      have h0 : (0 : ℝ) ≤ w856897 (Sum.inr i) := Nat.cast_nonneg _
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1),
        mul_nonneg (mul_nonneg h0 (zero_le_one.trans h1)) (sub_nonneg.2 h2)]
    have hcard := (w417854.w570712 N q w856897 hle).trans w898539
    have h := w911124 (w892367 (w105186 N q q')
      (w032252.w652956 N (w014484 σ₁ σ₀) q (w313276 q q') w856897 y (S ^ 10).toNNReal hm hcard))
    rw [hρ] at h
    exact h
  · intro Q _ ξ δ h
    have h1 := w854150
      (w032252.w825290 N q q' w856897 y (S ^ 10).toNNReal ξ δ h) (w105186 N q q')
    refine w892136 (w643525 := w961946) (fun B p => ?_) h1
    funext k
    simp only [w481745, w961946, w463641]
    rw [w417854.w128976]
  · intro Δ _ ζ t δ h
    have h1 := w701846 N (w014484 σ₁ σ₀) q (w313276 q q') w856897 y (S ^ 10).toNNReal ζ (w282623 t)
      (by
        rintro d ⟨i | i, l⟩ hk
        · simp [w014484] at hk
        · rfl) δ h
    have hb := w417854.w279046 (Q := fun k : σ₁ × Fin N => q (Sum.inl k.1)) t
    have h2 := w051597.w396166 h1 (w105186 N q q')
      (act' := fun p d => (w603319 t p.1 d, p.2)) (fun d => (hb d).prodMap Function.bijective_id)
      (w417854.w104786 t)
    exact w432844 (w643525 := w603319 t) hb (fun p d => rfl) h2

end w920300.v468098
