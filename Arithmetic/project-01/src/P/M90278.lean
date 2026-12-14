import P.M88224
import P.M07807

namespace w595962

open w242173.K w242173.K.w561525 Matrix w807688 w357067.K

theorem w637779 : ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → w340002) (y : ℕ → w340002)
    (ζ : w340002) (e : w340002 →+* ℂ), M ≠ 0 → 8 ∣ N → N ∣ M → e ζ = ex (1 / M ^ 2) →
    (∀ j < M ^ g * M ^ g, y j = W (v325453 (N * M) g (w744872 M g j) (w625787 M g j)) 0) →
    ((∃ (Ω : _) (κ : ℂ), w421579 Ω ∧ κ ≠ 0 ∧ ∀ (l : w529675 (Fin g) (N * M)) (b : w529675 (Fin g) N),
        v779970 N Ω (v422919 M (up l)) b = κ * e (W (w865754 l) (w865754 b))) ↔
      ((w313887 fun b => y (w899098 g M b) ≠ 0) ∧ w273579 ζ (D (g + M)) (T (g + M)) fun b => y (w899098 g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, w930221 g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := w212951
  obtain ⟨A, hA, -, w837217⟩ := w196953.w711585
  refine ⟨D, fun n => A n * (D n + 1), hD, Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y ζ e M₀ w376869 hM z hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : w529675 (Fin g) M) : w385834 Ω (w123946.v382633 (w123946.w837989 c)) = w071700 M Ω c :=
    congrArg _ (by ext <;> simp [v749107, w123946.v382633, w123946.w837989])
  have rule {κ} (w568087 : κ ≠ 0) (L B) :
      w930221 g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ w930221 g N M ζ W L B := by
    simp only [w930221]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' w568087, ← map_pow, ← map_pow, ← map_mul, ← map_mul, e.injective.eq_iff]
  refine ⟨fun ⟨Ω, κ, h, w568087, w⟩ => ?_, fun ⟨⟨w794211, w228561⟩, w⟩ => ?_⟩
  · have col (r : w529675 (Fin g) M) : w071700 M Ω r = κ * e (W (v325453 (N * M) g (w744872 M g (w865754 r))
        (w625787 M g (w865754 r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [w791820 h, v159054, show v749107 (0 : w529675 (Fin g) N) = 0 by ext <;> simp [v749107], ← w052982 (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (w753958 r),
        ← w052982 (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (w385834 Ω) (w971033 r)).trans (.trans (b := w385834 Ω (v422919 M (up (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [sym, v325453, ex] using this
    have v (r : w529675 (Fin g) M) : w385834 Ω (w123946.v382633 (w123946.w837989 r)) = κ * e (y (w899098 g M r)) := by
      rw [val, hy _ (w899098 g M r).2]
      exact col r
    refine ⟨⟨fun b => (w196953.w986028 (w376869.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB => ?_⟩
    · have := w837217 g M l (.trans (by decide) (w376869.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, w357067.K.row, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [w196953.w733006, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ), ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun _ _ => w568087))
    · obtain ⟨l, hl⟩ := (w899098 g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (w899098 g N).surjective ⟨B, hB⟩
      obtain rfl : w865754 l = L := congrArg Fin.val hl
      obtain rfl : w865754 b = B := congrArg Fin.val hb
      exact (rule w568087 _ _).1 (z ▸ (w125004 hM h col l b).2 (w l b))
  obtain ⟨κ, Ω, w568087, h, v⟩ := null g M w340002 e ζ z (w376869.trans hM) M₀ _ w794211 fun l le x hx => w228561 l le x fun P _ => hx P le_top
  exact ⟨Ω, κ, h, w568087, fun l b => (w125004 (W := fun L B => κ * e (W L B)) hM h (fun r => (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (w899098 g M r).2)))) l b).1 (z ▸ (rule w568087 _ _).2 (w _ (w899098 g _ l).2 _ (w899098 g _ b).2))⟩

theorem w696800.w412611 {ζ : w340002} {g N M : ℕ} {w : w529675 (Fin g) (N * M) → w529675 (Fin g) N → w340002}
    (h : w696800 ζ (M := M) w) (M₀ : M ≠ 0) (w376869 : 8 ∣ N) (hM : N ∣ M) {e : w340002 →+* ℂ} (he : e ζ = ex (1 / M ^ 2)) :
    ∃ (Ω : _) (κ : ℂ), w421579 Ω ∧ κ ≠ 0 ∧ ∀ l b, v779970 N Ω (v422919 M (up l)) b = κ * e (w l b) := by
  obtain ⟨D, T, -, -, key⟩ := w637779
  obtain ⟨e', Ω, κ, w681963, k⟩ := h
  have inj (s : ℕ) : Function.Injective (w865754 : w529675 (Fin g) s → ℕ) :=
    Fin.val_injective.comp (w899098 g s).injective
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ → w340002, ∀ l b, w l b = W (w865754 l) (w865754 b) :=
    ⟨Function.extend w865754 (fun l => Function.extend w865754 (w l) 0) 0, fun l b => by
      rw [(inj _).extend_apply, (inj _).extend_apply]⟩
  simp only [hW] at k ⊢
  exact (key g N M W _ ζ e M₀ w376869 hM he fun _ _ => rfl).2 ((key g N M W _ ζ e' M₀ w376869 hM w681963 fun _ _ => rfl).1 ⟨Ω, κ, k⟩)

end w595962
