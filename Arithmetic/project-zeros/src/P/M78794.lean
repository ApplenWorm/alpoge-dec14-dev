module

public import P.M91463
public import P.M71440
public import P.M69331
public import P.M42529
public import P.M94518
public import P.M48649
public import P.M09493
public import P.M77872
public import P.M44702
public import P.M08787
public import P.M57399
public import P.M68962
public import P.M65007
public import P.M75229
public import P.M67785
public import P.M00916
public import P.M59365
import P.M25890

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w046837

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v599355

open Classical

theorem w458683 {ce c : ℕ} {Θ B x : ℝ} {sc : w816080} {h η : ℝ} {n m r : ℕ} {σ : Type} [Fintype σ]
    {N' eq eq₂ q₃ : ℕ} {k₀ : ℤ} {a b : σ → w189047} {D R o e U δ δ₁ w943200 w801927 em : ℝ}
    (H : v724991 ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ w943200 w801927 em) :
    w362625 ce c Θ B x sc h η n m (σ ⊕ σ) (Fintype.card σ) N' eq (w394737 a) (w511159 σ eq eq₂) U := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w209487 : ((2 : ℝ) ^ eq₂) ≤ 2 ^ eq :=
    le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)) H.w260017
  have hle : eq₂ ≤ eq := by
    by_contra hc
    push_neg at hc
    have := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hc
    linarith
  refine ⟨H.w370779, H.n_eq, H.step, ⟨Sum.inl H.nonempty.some⟩, ?_, H.w265841, H.w880545, H.w206267, ?_, ?_, ?_, H.w221366, H.w764579, H.w146024, H.w883062⟩
  · rw [Fintype.card_sum]
    push_cast
    linarith [H.step.names]
  · rintro (α | α)
    · exact w594127.w206696.w342970 (H.w191703 α) _
    · exact w594127.w206696.w781461 (H.w191703 α) _
  · rintro (α | α)
    · exact hle
    · exact le_rfl
  · rintro (α | α)
    · exact H.w538480
    · exact H.w538480.trans w209487

theorem w488444 (hH : w416668) : ∃ (w269188 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ : ℕ) (q₃ : ℕ) [NeZero q₃] (k₀ : ℤ) (a b : σ → w189047) (D R o ν e U δ δ₁ w943200 w801927 em : ℝ),
    v724991 ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ w943200 w801927 em →
    w740721 w sc h η σ (2 ^ eq) (2 ^ eq₂) q₃ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ w943200 w801927
      em →
    Nonempty (w682268 w sc h η (σ × Fin N') (2 ^ eq₂) q₃ (fun α => w620148 (a α.1) (1 / 2))
      (fun α => b α.1) 0 (1 / 2)
      (N' * (D - h * (∑ α, w189047.wt (w134067 (a α) (1 / 2)) η m 0 (w355499 η)) * (eq * Real.log 2)) +
        C * h * Fintype.card σ * N' * (n ^ 2 + e * n * (eq * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N') (Real.sqrt N' * o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')))
      (C * e + w648824.v670591 sc 9) (3 * sc.n * Real.log sc.Y) (U - eq * Real.log 2 - c * Real.log sc.T) (C * δ + w648824.v670591 sc 9)
      (δ₁ + w648824.v670591 sc 9) w943200 (C * N' * (w801927 + Θ ^ C)) (C * N' * em)) := by
  obtain ⟨c₀, w054985⟩ := v468098.w833195 hH
  obtain ⟨w390472, w907243⟩ := w821168 c₀
  obtain ⟨w524458, w812727⟩ := w045752 hH c₀
  obtain ⟨w425516, C, w221389, -, w194011⟩ := w803869 c₀ 2
  refine ⟨w390472 + w524458 + w425516, C, by linarith, fun ce hce => ?_⟩
  obtain ⟨c₁, hR⟩ := w907243 ce (by omega)
  obtain ⟨c₂, w513829⟩ := w812727 ce (by omega)
  obtain ⟨c₄, hN⟩ := w194011 ce (by omega)
  refine ⟨c₁ + c₂ + c₄, ?_⟩
  intro Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ _ k₀ a b D R o ν e U δ δ₁ w943200 w801927 em H s
  have w904492 := w458683 H
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have hh : 0 < h := lt_of_lt_of_le (by positivity) H.w370779.w712866
  have hη : 0 < η := H.w890138
  have w018422 : η ≤ 1 / 50 := H.w551512.trans (by norm_num)
  have hβ : (w763012.w827927 hh hη w018422 0 (w355499 η)).β = h := by simp [w763012.w827927]
  obtain ⟨w889606, w160648, ⟨Ω, w760459⟩, w758234⟩ := hR _ (by omega) Θ B x w sc h η n m (σ ⊕ σ) (Fintype.card σ) N' eq
    (w394737 a) (w511159 σ eq eq₂) U hh hη w018422 w904492
  obtain ⟨w632629, hM1, hM2, hM3, w886819, w142431, h5, w857197, w521530⟩ := w513829 _ (by omega) Θ B x w sc h η n m (σ ⊕ σ)
    (Fintype.card σ) N' eq (w394737 a) (w511159 σ eq eq₂) U w904492
  have hqf : w453241 σ (2 ^ eq) (2 ^ eq₂) = fun α => 2 ^ w511159 σ eq eq₂ α := funext (w319179 eq eq₂)
  have w688534 : w920300.Frame c₀ sc (w763012.w827927 hh hη w018422 0 (w355499 η)) (2 * Θ) (eq * Real.log 2) N'
      (w076720 h η a) (w453241 σ (2 ^ eq) (2 ^ eq₂)) Ω := by
    rw [hqf]
    exact w760459
  let J : ∀ α, w.w514595 sc (w453241 σ (2 ^ eq) (2 ^ eq₂) α) (w076720 h η a α) := fun α =>
    Sum.rec (motive := fun α => w.w514595 sc (w453241 σ (2 ^ eq) (2 ^ eq₂) α) (w076720 h η a α))
      (fun β => (w632629 (Sum.inl β)).some) (fun β => (w632629 (Sum.inr β)).some) α
  let M : σ ⊕ σ → ℕ := fun α => 2 ^ (w511159 σ eq eq₂ α + 2 * sc.n)
  have w844882 : ∀ α, ((w453241 σ (2 ^ eq) (2 ^ eq₂) α : ℕ) : ℝ) *
      ((w763012.w827927 hh hη w018422 0 (w355499 η)).β * sc.T) ^ c₀ ≤ M α := by
    intro α
    rw [hβ, w319179]
    exact hM1 α
  have w589236 : ∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * w453241 σ (2 ^ eq) (2 ^ eq₂) α →
      Nonempty (w.w514595 sc Q (w076720 h η a α)) := by
    intro α Q _ h1 h2
    rw [w319179] at h2
    exact hM3 α Q h1 h2
  let q' : σ → ℕ := fun _ => 2 ^ (5 * sc.n)
  have w693152 : ∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ q' i := by
    intro i
    push_cast [q']
    exact h5
  have w423161 : ∀ i, (q' i : ℝ) * ((w763012.w827927 hh hη w018422 0 (w355499 η)).β * sc.T) ^ (2 * c₀) ≤
      w453241 σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i) := by
    intro i
    rw [hβ, w319179]
    push_cast [q']
    exact w857197 (Sum.inr i)
  let ζ' : ∀ i, w551197 w sc (q' i) (w076720 h η a (Sum.inr i)) := fun i => (w521530 (Sum.inr i)).choose
  have hζ' : ∀ i (X : w131897 → ZMod (q' i)), w369767 X →
      |w225675 ((ζ' i).Y X) ^ 2 - w081091 sc.n (w076720 h η a (Sum.inr i)) (w076720 h η a (Sum.inr i))| ≤
        1 / sc.T := fun i X hX => (w521530 (Sum.inr i)).choose_spec.w803044 X hX
  obtain ⟨w872185, w791017, w124710, w446229, w752278⟩ := s.w305471
  have hν := w487669 ce (c₁ + c₂ + c₄) Θ B x w sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ w943200 w801927 em ν H s
  obtain ⟨⟨w286784, w895294, w412683, w216636, w350595⟩, ⟨w261273, w200324, w958203, w114691, w326166, w103330, w186249, w266164⟩, w074350, w809400, w888237, w539055, w892391, w533896, w211120, w002111,
    w282909, w829801, w861260, w648154⟩ := hN _ (by omega) Θ B x w sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ w943200 w801927 em H q'
    (fun _ => rfl) (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T)
    (N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2)) (Real.sqrt N' * o + 1 / sc.T) (e + 2 / sc.T) rfl rfl rfl rfl
  have w575374 := w648762 (N := N') w758234 w895294 w412683 w216636 s.rat hν w350595 w286784
  have w143865 := w908444 (fun α => (w872185 α).tow889322) (fun α => (w791017 α).tow889322) N' w752278
  have w619423 : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ w511159 σ eq eq₂ α : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.w514595 sc Q ((w394737 a α).w321324 h η)) := fun α =>
    ⟨M α, inferInstance, (w886819 α).1, (w886819 α).2.2.2,
      hM3 α (M α) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))⟩
  have hcf : ∀ k : (σ ⊕ σ) × Fin N', w623087 (w273877 (fun α => (w872185 α).tow889322) (fun α => (w791017 α).tow889322) N' k)
      ((J k.1).tow223076.tow889322) (2 / sc.T) := by
    rintro ⟨α | α, i⟩
    · exact (w298961 (q := 2 ^ eq₂) w889606 (w142431 (Sum.inl α)) (w619423 (Sum.inl α)) (w791017 α) (J (Sum.inl α))).1
    · exact (w298961 (q := 2 ^ eq) w889606 (w142431 (Sum.inr α)) (w619423 (Sum.inr α)) (w872185 α) (J (Sum.inr α))).1
  have w273250 := w623087.v361912 hcf
  have hy₀ : ∀ X : w131897 → ∀ k : (σ ⊕ σ) × Fin N', ZMod (w453241 σ (2 ^ eq) (2 ^ eq₂) k.1), w369767 X →
      w.v090508 ((w486739 N' s.y).Y X) (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) *
        Real.log sc.T) (N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2)) (Real.sqrt N' * o + 1 / sc.T) ∧
      dist ((w486739 N' s.y).Y X) (w.w300709 N' J fun k ω => X ω k) ≤
        (e + 2 / sc.T) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) := fun X hX =>
    ⟨w575374 X hX, le_trans (dist_triangle _ _ _) (le_trans (add_le_add (w143865 X hX) (w273250 X hX)) w892391)⟩
  have hI : w595660 w.A := fun ℓ x x' hx hx' => w153343 w.exact ℓ hx hx'
  obtain ⟨w856897, w815254, y', -, hnr, w098450, w424745, hkp, w495259⟩ := w054985 w hI sc (w763012.w827927 hh hη w018422 0 (w355499 η))
    (2 * Θ) (eq * Real.log 2) w160648 σ σ N' (w076720 h η a) (w453241 σ (2 ^ eq) (2 ^ eq₂)) Ω w688534 J M w844882 hM2 w589236 q'
    w693152 w423161 ζ' hζ' (w486739 N' s.y) _ _ _ (e + 2 / sc.T) hy₀ w261273 w200324 w958203 (by rw [hβ]; exact w114691) w326166 w103330 w186249 w266164
    ((h * sc.T) ^ 2) sc.T (1 / sc.T) w758234 w074350 (by rw [hβ]; exact w809400) (by rw [hβ]; exact w888237)
  have w032394 : 0 ≤ w648824.v670591 sc 9 := Real.rpow_nonneg (by linarith) _
  have hmn : m ≤ sc.n := by
    have := H.w206267
    rw [← H.n_eq] at this
    exact_mod_cast this
  have w412901 : ∀ k : σ × Fin N', (w620148 (a k.1) (1 / 2)).v364617 m 0 (w355499 η) := fun k =>
    w594127.w206696.w342970 (H.w191703 k.1) _
  have w495434 : ∀ k : σ × Fin N', w623087 ((J (Sum.inl k.1)).tow223076.tow889322) ((w791017 k.1).tow889322) (2 / sc.T) := fun k =>
    (w298961 (q := 2 ^ eq₂) w889606 (w142431 (Sum.inl k.1)) (w619423 (Sum.inl k.1)) (w791017 k.1) (J (Sum.inl k.1))).2
  have w041723 : w623087 y' (w889322.v361912 fun k : σ × Fin N' => (w791017 k.1).tow889322)
      ((e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) +
        Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2)) := fun X hX =>
    le_trans (dist_triangle _ _ _) (add_le_add (hnr X hX) (w623087.v361912 w495434 X hX))
  have w110892 : w648824.w974681 sc (fun k : (σ ⊕ σ) × Fin N' => w076720 h η a k.1) (w486739 N' s.y)
      (3 * sc.n * Real.log sc.Y) U δ := by
    rw [w618513]
    exact w220588 N' s.abv
  refine ⟨⟨y', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hβ] at w098450
    exact w975957 w098450 w211120 w533896 w002111
  · by_cases hx : ∃ X : w131897 → (Box fun _ : σ × Fin N' => 2 ^ eq₂), w369767 X
    · obtain ⟨X, hX⟩ := hx
      refine (le_of_eq (w865476 y' X hX)).trans ?_
      have e1 := w998294.w928424 (y'.Y X) ((w889322.v361912 fun k : σ × Fin N' => (w791017 k.1).tow889322).Y X)
      have e2 : w225675 ((w889322.v361912 fun k : σ × Fin N' => (w791017 k.1).tow889322).Y X) ^ 2 ≤
          (m + 1) * Fintype.card (σ × Fin N') :=
        w243482.w781025 (q := 2 ^ eq₂) (a := fun k : σ × Fin N' => w620148 (a k.1) (1 / 2))
          w857782 hh hη w018422 hmn w412901 (fun k => w791017 k.1) (fun k => w446229 k.1) X hX
      have w033666 : w225675 ((w889322.v361912 fun k : σ × Fin N' => (w791017 k.1).tow889322).Y X) ≤
          Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) := (le_abs_self _).trans (Real.abs_le_sqrt e2)
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have w574061 : Real.sqrt (Fintype.card (σ × Fin N')) ≤ Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))
      have w727708 := Real.sqrt_nonneg ((m + 1) * Fintype.card (σ × Fin N'))
      have w694113 := (w041723 X hX).trans w829801
      calc w225675 (y'.Y X) ≤ _ := e1
        _ ≤ Real.sqrt (Fintype.card (σ × Fin N')) + Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) :=
          add_le_add w694113 w033666
        _ ≤ C * Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) := by
          have h7 := mul_le_mul_of_nonneg_right w221389 w727708
          linarith
    · unfold w117493
      rw [dif_neg hx]
      exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  · exact ⟨fun k => w791017 k.1, fun k => w446229 k.1, fun X hX => (w041723 X hX).trans w282909⟩
  · intro Q _ hQ hQl w468266
    have hU' : U - eq * Real.log 2 - ((c₁ + c₂ + c₄ : ℕ) : ℝ) * Real.log sc.T ≤ U := by
      have u1 : 0 ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
      have w780697 : 0 ≤ ((c₁ + c₂ + c₄ : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg w857782)
      linarith only [u1, w780697]
    have hk := w125834 (w486739 N' s.y) w110892 (Q₀ := fun _ : σ => 2 ^ (eq + 2 * sc.n))
      (fun j => (w886819 (Sum.inr j)).1)
      (fun j => ⟨(w886819 (Sum.inr j)).2.1, (w886819 (Sum.inr j)).2.2.1.trans (by
        have w991243 := Real.log_nonneg w857782
        linarith only [w991243])⟩)
      (fun j => (hM3 (Sum.inr j) (2 ^ (eq + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))).some)
      (Q := Q) hQ (fun k => ⟨(hQl k).1, (hQl k).2.trans hU'⟩) w468266
    refine w879698 (hkp _ _ hk) ?_
    have w009678 : (Fintype.card ((σ ⊕ σ) × Fin N') : ℝ) = 2 * Fintype.card (σ × Fin N') := by
      simp only [Fintype.card_prod, Fintype.card_sum]
      push_cast
      ring
    have w344415 : Real.sqrt 2 ≤ 2 := by
      have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have h2 := Real.sqrt_nonneg 2
      nlinarith only [h1, h2]
    have hδ := H.w832733
    have w099518 : δ * Real.sqrt 2 ≤ C * δ + w648824.v670591 sc 9 := by
      have w456038 := mul_le_mul_of_nonneg_left w344415 hδ
      have w475049 := mul_le_mul_of_nonneg_right w221389 hδ
      linarith only [w456038, w475049, w032394]
    rw [w009678, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc δ * (Real.sqrt 2 * Real.sqrt (Fintype.card (σ × Fin N'))) =
        (δ * Real.sqrt 2) * Real.sqrt (Fintype.card (σ × Fin N')) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right w099518 (Real.sqrt_nonneg _)
  · intro ζ₁ hζ₁
    have h1 := w334821 s.upper N' ζ₁ hζ₁
    have h2 := w495259 (w889322.smul (1 / 2) (w889322.v361912 fun k => (ζ₁ k).tow889322)) (w161764 σ q₃ N') _ h1
    have hact : (w603319 (w161764 σ q₃ N') : (∀ k : σ × Fin N', ZMod (w453241 σ (2 ^ eq) (2 ^ eq₂) (Sum.inl k.1))) →
        (Box fun _ : σ × Fin N' => q₃) → _) = w961946 := by
      funext X d k
      simp [w603319, w961946, w161764]
    rw [hact] at h2
    refine w879698 (w878660.w073360 (fun X hX => ?_) h2) ?_
    · show _ = (0 : ℝ≥0) • w851296 w.A.tow058570 X ⊞₂ _
      rw [w903466.zero_smul', w357961.w903466.w305512]
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right w032394) (Real.sqrt_nonneg _)
  · exact w132258 (w424745 w943200 (N' * w801927) (N' * em) (w372630 N' s.mod) w539055) w861260 w648154

end w920300.v599355.w046837
