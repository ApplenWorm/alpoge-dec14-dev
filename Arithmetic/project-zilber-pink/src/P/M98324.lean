import P.M27481
import P.M27190

noncomputable section
namespace w439130.v274497
open MvPolynomial NumberField w357961.w560388.w846893 w439130.V w439130.V.v817492 w439130.V.w618655 w439130.One
open w439130.w906888 w439130.w906888.w487073

section
variable {F : Type} [Field F] [NumberField F]

private theorem w652693 {σ : Type} {e e' : ℕ} {h h' : ℝ} {t : σ → F} (H : w739731 e h t) (he : e ≤ e') (hh : h ≤ h') :
    w739731 e' h' t :=
  let ⟨P, h₁, h₂, h₃, h₄⟩ := H
  ⟨P, h₁, h₂.trans he, fun a => (h₃ a).trans hh, h₄⟩

omit [NumberField F] in
private theorem w700975 {Φ : Type} {v : Φ → F} {b : Bool} {μ : Option (Φ × (Bool × Bool → ℤ))} {y : F × F × ℤ × ℤ}
    (h : v760179 v b μ y) (u : Bool × Bool → Fˣ) (h₀ : y.2.1 ≠ 0) : μ.elim 0 (w864373 v u) = v687809 u b y := by
  refine mul_left_cancel₀ h₀ ((h.spec u).trans ?_)
  rw [v687809, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h₀, mul_assoc]
  simp

private theorem v037104 {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' W : ℕ} {κ : w289150 σ s s' r}
    {z : w636955 (σ ⊕ Fin r) s s' r' F} (h : κ.v703907 z W) (hx : ∀ l, z.x l ≠ 0) : ∀ i, (κ.v493246 z i).2.1 ≠ 0 := by
  rintro ((((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j))
  exacts [one_ne_zero, one_ne_zero, hx l, one_ne_zero, (h.2.2 _).ne_zero, h.2.1.ne_zero, (h.2.2 _).ne_zero, one_ne_zero,
    mul_ne_zero (by split_ifs <;> simp) (h.2.2 _).ne_zero]
end

theorem w691151 : w550665 := by
  classical
  rintro w630835 w727006 w436837 w123472 a G G' ⟨w522146, up⟩ hM hF F _ _ σ _ _ r 𝓛 c₀ K k δ l y g Q x V A J Λ hr hs hk hK hδ hy hl ha hg w552858
    ⟨γ', _, c', r', ν, w289069, hc', hr', hq, hN⟩ w513829 hH w169087
  obtain ⟨mono, w857491, add, -⟩ := (w727006 a).2.2 G w522146
  obtain ⟨l', e₁, e₂, e₃, e₄⟩ := w632354 hr (by omega : r ≤ K) hk hl
  have lt : l < 2 ^ l := Nat.lt_two_pow_self
  rw [pow_succ] at ha
  have sec := fun γ Φ ψ 𝓜 𝒩 j I => w123472 σ γ Φ ψ (Fintype.card σ) r r' K δ l y l' 𝓛 𝓜 𝒩 j I hr hK hy e₁
  have w560959 : l + 10 * K + 10 ≤ K * 2 ^ l * (l + 10 * K + 10) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have w989068 : K * 2 ^ l * (l + 10 * K + 10) ≤ a ^ 3 := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  generalize K * 2 ^ l * (l + 10 * K + 10) = W at sec w560959 w989068
  generalize l + 10 * K + 10 = D at sec w560959 e₂ e₃
  have pa : ∀ e ≤ 100, a ^ e ≤ G^[1] g := fun e he => w857491 0 g a e (by omega) (he.trans (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))
  have K1 : K ≤ G^[1] g := le_trans (by rw [pow_one]; omega) (pa 1 (by norm_num))
  have w352017 : W ≤ G^[1] g := w989068.trans (pa 3 (by norm_num))
  have n₁ : _ ≤ G^[2] g := (add 1 g K W K1 w352017).1
  have n₂ : _ ≤ G^[2] g := (add 1 g (G g) K le_rfl K1).1
  have n₃ : _ ≤ G^[2] g := (add 1 g W W w352017 w352017).1
  have n₄ : _ ≤ G^[3] g := (add 2 g ((W + 1) ^ 2) (K + 1) (by nlinarith) (by omega)).1
  have w337845 : G (G^[2] g) = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have w294147 : _ ≤ G^[4] g := (add 3 g _ _ le_rfl le_rfl).1
  have w948922 : G^[4] g ≤ G' g := (mono 4 9 g g (by norm_num) le_rfl).trans (up g)
  have w085986 : G^[2] g ≤ G^[3] g := mono 2 3 g g (by norm_num) le_rfl
  clear mono w857491 add pa up
  generalize G^[2] g = g₂ at *
  generalize G^[3] g = g₃ at *
  have w459173 : 0 ≤ Λ := by
    obtain ⟨-, -, m, -, h, -⟩ := hN
    exact (v896959.w779849 m).trans h
  have H1 : 1 + Λ ≤ v319926 c₀ + Λ := add_le_add (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))) le_rfl
  have E₁ : w697787 F ≤ w067547 (G' g) F := (w630835 F).1 ▸ ((w630835 F).2 1).2.2 _ (by omega)
  have E₃ : w067547 g₃ F ≤ w067547 (G' g) F := ((w630835 F).2 g₃).2.2 _ (by omega)
  have E₀ := ((w630835 F).2 (G' g)).1
  have w765248 : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (v319926 c₀ + Λ + w067547 (G' g) F) ≤ J := fun t h => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) w513829
    exact_mod_cast h.trans ((Nat.mul_le_mul_left _ (Nat.lt_pow_self (by omega : 1 < Q + 2)).le).trans
      ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))))
  have w641148 : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (v319926 c₀ + Λ) ≤ J := fun t h =>
    (mul_le_mul_of_nonneg_left (by linarith) t.cast_nonneg).trans (w765248 t h)
  have w413276 : Q + 2 ≤ (Q + 2) ^ g₃ := Nat.le_self_pow (by omega) _
  have HJ : v319926 c₀ + Λ ≤ J := by simpa using w641148 1 (Nat.mul_pos (by omega) (by omega))
  have w847787 : 0 ≤ J := by linarith
  obtain ⟨u, w568087, κ₁, u₁, w188269, u₃, u₄, u₅⟩ := w436837 F σ r r' _ K k D W l' 𝓛 c₀ (Fintype.equivFin σ).symm x V A ν J Λ hr hK hk e₂
    w560959 e₃ w552858 hN ((mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)).trans
      (w765248 _ (le_trans (by rw [mul_assoc, mul_comm (K + 1)]; omega) (Nat.le_mul_of_pos_left _ (by omega))))) hH w169087
  rcases hM F σ γ' _ r r' δ g D W l' 𝓛 c₀ (Fintype.equivFin σ).symm c' x V A ν Λ hs (by omega) hr' e₂ w560959 w989068 hg w289069 hc' hδ w552858
    hN hq with h | ⟨γ, Φ, ψ, _, _, _, 𝓜, I, c, j, 𝒩, ϑ, v, val, size, sat, hc, w104601, pt, w573381, hz, all⟩
  · refine w652693 h (by omega) ((le_div_iff₀' (by positivity)).2 ?_)
    have := w641148 ((Q + 1) * G g) (Nat.mul_le_mul (by omega) (by omega))
    push_cast at this
    linarith
  choose f₀ hf₀ using fun w => all _ (w188269 _ (.inl ⟨w, rfl⟩))
  choose f₁ hf₁ using fun w => all _ (w188269 _ (.inr ⟨w, rfl⟩))
  obtain ⟨-, -, rep⟩ := w104601 F c _ ϑ v sat pt
  rw [hz] at rep
  have w536605 := fun f i => w700975 ((rep f).2.2 i) u (v037104 (rep f).1 w552858.ne_zero i)
  have w464261 := fun f => w700975 (rep f).2.1 u (pow_ne_zero _ ((rep f).1.2.2 _).ne_zero)
  have le : G g ≤ g₂ := by omega
  have w236842 : ∀ {ι : Type} {P : MvPolynomial ι ℤ}, v992012 (G g) P → v992012 g₂ P := fun h =>
    ⟨h.1.trans le, h.2.trans (Nat.pow_le_pow_right two_pos le)⟩
  have deg : ∀ {p : ℕ} [Fact p.Prime] {ι : Type} {P : v129527 (w357961.w080701.w702044 p) fun _ : ι => 2 ^ l + 1},
      P ∈ w271546 p _ _ 1 (20 * K * W : ℕ) → P ∈ w271546 p _ _ 1 g₂ := fun h =>
    w606670.2 fun b hb => (w606670.1 h b hb).trans (Nat.cast_le.2 (by linarith))
  obtain ⟨v₁, v₂, v₃, w093647, w330774, w913230, w843549⟩ := val
  have cs : 𝓛.s ≤ Fintype.card σ := (Fintype.card_fin _).ge.trans (Fintype.card_le_of_embedding 𝓛.e)
  refine w652693 (hF γ Φ _ ψ _ _ 𝓜 I 𝒩.classes (2 ^ l + 1) g₂ Q ⟨v₁, v₂, v₃.trans le, w236842 w093647,
    ⟨w330774.1.trans le, fun i => w236842 (w330774.2 i)⟩, fun f => ⟨(w913230 f).1.trans le, fun i => w236842 ((w913230 f).2 i)⟩, fun b => w236842 (w843549 b)⟩
    ⟨size.1.trans le, fun f i => ⟨(size.2 f i).1.trans le, fun b μ h => ((size.2 f i).2 b μ h).trans le⟩⟩ hs (Nat.succ_pos _)
    (by omega) (fun p _ hp c hc Ω _ _ T Θ v h₁ h₂ => ?_) F J c _ ϑ v u f₀ f₁ ?_ (fun i => ?_) sat pt
    (fun f => (w573381 f).trans ?_) (fun b => (u₁ b).trans (mul_le_mul_of_nonneg_right ?_ w847787)) (fun w i => ?_) (fun w i => ?_) ?_)
    (by omega) le_rfl
  · obtain ⟨P, P₁, P₂, P₃⟩ := sec γ Φ ψ 𝓜 𝒩 j I w104601 p (by omega) c hc Ω T Θ v h₁ h₂
    exact ⟨P, deg P₁, P₂, fun f => let ⟨R, R₁, R₂⟩ := P₃ f; ⟨R, deg R₁, R₂⟩⟩
  · have := w765248 ((Q + 2) ^ g₃) (Nat.le_mul_of_pos_right _ (by omega))
    rw [w337845]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans this
  · have := w641148 ((Q + 2) ^ g₃ * G g) (Nat.mul_le_mul_left _ (by omega))
    rw [w337845]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (hc i) (by positivity)).trans (by rwa [← mul_assoc])
  · have h₂ : (G g * (K + 1) : ℝ) ≤ g₂ := by exact_mod_cast (by linarith : G g * (K + 1) ≤ g₂)
    linarith [mul_le_mul_of_nonneg_left (add_le_add HJ hH) (Nat.cast_nonneg (α := ℝ) (G g)), mul_le_mul_of_nonneg_right h₂ w847787]
  · exact_mod_cast (by omega : 6 * K + 1 ≤ g₂)
  · exact (congrArg w (w536605 _ i)).trans_le (hf₀ w ▸ u₃ w i)
  · exact (congrArg w (w536605 _ i)).trans_le (hf₁ w ▸ u₄ w i)
  · have e : ∀ f, 𝒩.classes.w464261 v u f = _ := w464261
    have h : Module.finrank ℚ F * J ≤ w136331 (𝒩.classes.w464261 v u) f₀ f₁ := by
      simpa only [w136331, e, hf₀, hf₁] using u₅
    exact h.trans (le_mul_of_one_le_left ((mul_nonneg (Nat.cast_nonneg _) w847787).trans h) (Nat.one_le_cast.2 (by omega)))

end w439130.v274497
