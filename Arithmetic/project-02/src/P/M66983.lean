import P.M32405
import P.M56606

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704
open scoped Classical

def w030496 : Prop := w066914 fun F _ _ _ => w066914 fun E _ _ _ => ∀ (P : v185051 F) (T : Ext E) (D : w098372 F T)
  (R : FinitePlace F →₀ ℝ) (n : ℕ) (χ a : ℝ), n ≠ 0 → 0 ≤ χ → ∃ y : AbsoluteValue w687479 ℝ → ℝ,
    (Function.support fun v => y (T.fin v)).Finite ∧ (∀ v, y (T.inf v) = a) ∧
    (∀ v, y (T.fin v) = D.t v * (R (D.fin v) * v558972 (D.fin v) + χ * (P.w444202 (D.fin v) - Real.log (D.fin v n)))) ∧
    T.v333875 y ≤ finrank ℚ E * ((R.sum (fun l k => k * v558972 l) + χ * v341924 F) / finrank ℚ F + χ * Real.log n + a)

def w448923 : Prop := ∀ g d N₀ J : ℕ, 2 ≤ g → ∃ A : ℝ, 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, w147547 fun F K _ _ _ _ _ _ C =>
  w066914 fun E _ _ _ => ∀ (Y : Frame w687479 K) (n₀ n₁ s r : ℕ) (b : Fin s → w687479) (u : Fin r → Fin s → w687479)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℝ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), w231743 F ≤ w231743 E → finrank ℚ F ≤ d →
  w236986 w687479 K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → v721114 C g n₀ n₁ N₀ Y b e A₀ →
  w878740 F b u η → w972721 g n₀ n₁ N₀ J m Y b e u ε B → (∀ l, w179684 C Y g l J (R l)) →
  Submodule.span w687479 (.range f) = Y.R m 0 → v468383 C Y m f γ γ' → w907786 γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * v558972 l) + (2 * g - 2) * v341924 F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + v341924 F + 1))

theorem w351034 (pl : w110534) (w603763 : w461053) : w030496 := by
  intro F _ _ _ E _ _ _ P T D R n χ a hn hχ
  obtain ⟨y, w223984, y2, w501625, w822701⟩ := w603763 F E P T D 0 n χ a hn hχ
  obtain ⟨z, w617143, w020316⟩ := (pl.plain E).1 T 0 fun v => D.t v * (R (D.fin v) * v558972 (D.fin v))
  have s0 : (Function.support fun l => R l * v558972 l) ⊆ R.support := fun l hl =>
    Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hl)
  have w085608 := R.support.finite_toSet.subset s0
  have f1 : (Function.support fun v => z (T.fin v)).Finite :=
    (w085608.preimage' fun w _ => D.fibre w).subset fun v w573381 => right_ne_zero_of_mul ((w020316 v).symm.trans_ne w573381)
  have s1 := D.w424332 _ w085608
  have d0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [finsum_eq_sum_of_support_subset _ s0, mul_comm, ← eq_div_iff d0.ne'] at s1
  refine ⟨y + z, (w223984.union f1).subset (Function.support_add _ _), fun v => by simp [y2, w617143],
    fun v => by simp [w501625, w020316, mul_add, add_comm], ?_⟩
  simp only [Ext.v333875, Pi.add_apply, w617143, Pi.zero_apply, add_zero, Finsupp.sum_zero_index, zero_add] at w822701 ⊢
  rw [finsum_add_distrib w223984 f1, ← add_assoc]
  simp only [w020316, s1]
  refine (add_le_add_left w822701 _).trans_eq ?_
  rw [Finsupp.sum]
  ring

private theorem v578396 {V m e w123946 w344057 ty Y c w916632 η A B t : ℝ} (he : 0 < e) (hm : 2 ≤ m)
    (hη : 0 ≤ η) (hA : w916632 ≤ A) (h1 : e * (V - w123946) ≤ w344057) (h2 : w344057 ≤ m * (m - 1) / 2 * ty + e * (B + t))
    (h3 : ty ≤ e * (Y + c + w916632 * η)) : 
    V ≤ m * (m - 1) / 2 * (Y + A * η) + (w123946 + m * (m - 1) / 2 * c) + B + t := by
  have w747348 : m * (m - 1) / 2 * ty ≤ m * (m - 1) / 2 * (e * (Y + c + w916632 * η)) :=
    mul_le_mul_of_nonneg_left h3 (by nlinarith)
  have w583709 : m * (m - 1) / 2 * (Y + c + w916632 * η) ≤ m * (m - 1) / 2 * (Y + c + A * η) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith)
  have w462446 := mul_le_mul_of_nonneg_left w583709 he.le
  refine le_of_mul_le_mul_left ?_ he
  nlinarith

theorem w469357 (pl : w110534) (w097175 : w922262) (ch : w527779) (st : w295025) (left : v141759) (w312279 : w396120)
    (psum : w030496) : w448923 := by
  intro g d N₀ J hg
  obtain ⟨w119390, w626069, w844735⟩ := w312279 d N₀ J
  choose w151962 w436837 w774704 using fun s => w097175.height d s
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), w151962 s := Finset.sum_nonneg fun s _ => w436837 s
  refine ⟨w119390 * (d * d + 1) + ∑ s ∈ Finset.range (N₀ + 1), w151962 s + (2 * g - 2) * N₀, by positivity, fun m hm => ?_⟩
  obtain ⟨w123946, hleft⟩ := left N₀ m (dim g m) (by omega)
  refine ⟨w123946 + m * (m - 1) / 2 * ((2 * g - 2) * Real.log N₀.factorial + (2 * g - 2) * (N₀ * N₀)), ?_⟩
  intro F K _ _ _ _ _ _ n C E _ _ _ Y n₀ n₁ s r b u e R f γ γ' A₀ η ε B hFE hd hgen h₀ h₁ hodd hrs hη w387345 hmo w495259
    hR w217862 hno
  obtain ⟨w934459, w985800⟩ := st F K n C g n₀ n₁ N₀ s Y b e A₀ w387345
  obtain ⟨P⟩ := pl.w473136 F
  obtain ⟨c, q, ⟨hq, hq', hc⟩, w852486⟩ := w844735 F K n C hd P Y s r g n₀ n₁ b u η _ e R w934459 hmo hgen hg h₀ h₁ hodd
    w387345.rat.2 w985800 hR
  obtain ⟨Z, w512847⟩ := w495259 _ ((((ch K Y).2.2 Y).2.2 m).2.2 _ f w217862)
  obtain ⟨E', _, _, _, w004449, w459613⟩ := (pl.plain E).2.1 Z
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨D⟩ := pl.below F E' T (hFE.trans w004449)
  choose ι hι using fun a : F => (hFE.trans w004449) (up a) ⟨a, rfl⟩
  obtain ⟨y, hy, hyi, hyf, w500833⟩ := psum F E' P T D R N₀.factorial (2 * g - 2) ((2 * g - 2) * (N₀ * (N₀ + η)))
    N₀.factorial_ne_zero hχ
  obtain ⟨l, hl, hlv, hlt⟩ := hleft F K n C E E' T Y Y s b f γ γ' hT w004449 w934459
    (fun j => w217862 ▸ Submodule.subset_span ⟨j, rfl⟩) hno
  have w055743 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hW := w387345.height
  have hL := (pl.plain F).2.2.2.1
  have hsN : s ≤ N₀ := by have := w387345.card; omega
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hE : (0 : ℝ) < finrank ℚ E' := by exact_mod_cast finrank_pos
  have hd' : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  generalize A₀ * (C.H + 1) = W at *
  have w547309 : 0 ≤ W := w055743.trans hW
  have x0 : 0 ≤ W + v341924 F + 1 := by positivity
  have x1 : 0 ≤ w119390 * (d * d + 1) * (W + v341924 F + 1) := by positivity
  have w838305 := mul_nonneg hS x0
  have w862646 : 0 ≤ (2 * g - 2) * N₀ * (W + v341924 F + 1) := by positivity
  have hh : w119390 * (finrank ℚ F * (finrank ℚ F * W) + ht b + v341924 F + 1) ≤ η + (w119390 * (d * d + 1) +
      ∑ s ∈ Finset.range (N₀ + 1), w151962 s + (2 * g - 2) * N₀) * (W + v341924 F + 1) := by
    have w223984 : (finrank ℚ F : ℝ) * (finrank ℚ F * W) ≤ d * (d * W) := by gcongr
    have y2 : 0 ≤ (d : ℝ) * d * (v341924 F + 1) := by positivity
    have w501625 : w119390 * (finrank ℚ F * (finrank ℚ F * W) + ht b + v341924 F + 1) ≤ w119390 * ((d * d + 1) * (W + v341924 F + 1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) w626069
    nlinarith
  have key := w512847 E' T (fun ν w => (c ν w).map ι) (fun _ => ι q) _ y l w459613
    (fun ν => ⟨fun h => hq (by have := hι q; rw [h] at this; simpa [up] using this.symm), fun w hw =>
      ⟨fun h => (hc ν w hw).1 ?_, fun i => by simpa only [Matrix.map_apply, hι] using ((hc ν w hw).2 i).trans hh⟩⟩)
    (by simpa only [hι] using hq'.trans hh) (fun a => (w774704 s F hd b r u η hη w934459.points hmo a).trans ?_) hy hl hlv
    (fun v => ?_) (fun v => ?_)
  · refine v578396 hE (by exact_mod_cast hm) (w916632 := (2 * g - 2) * N₀) hη ?_ hlt key (w500833.trans (le_of_eq (by ring)))
    have : 0 ≤ w119390 * (d * d + 1) := by positivity
    linarith
  · have e1 : (algebraMap E' w687479).mapMatrix ((c ν w).map ι) = (algebraMap F w687479).mapMatrix (c ν w) := by
      ext i j; exact hι _
    have e2 := (algebraMap E' w687479).map_det ((c ν w).map ι)
    rw [h, e1, ← RingHom.map_det, map_zero] at e2
    exact (map_eq_zero _).1 e2.symm
  · have w223984 : w151962 s ≤ ∑ s ∈ Finset.range (N₀ + 1), w151962 s :=
      Finset.single_le_sum (fun s _ => w436837 s) (Finset.mem_range.2 (by omega))
    have y2 : w151962 s * (ht b + v341924 F + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), w151962 s) * (W + v341924 F + 1) :=
      mul_le_mul w223984 (by linarith) (by positivity) hS
    nlinarith
  · obtain ⟨σ, hσ⟩ := hT.inf v
    have e1 : ⇑(T.inf v) = fun a => ‖σ a‖ := funext hσ
    have e2 := (w097175.pole (T.inf v) s r b u).1 η hη (e1 ▸ hmo.inf σ)
    have w694113 : (r : ℝ) ≤ N₀ := by exact_mod_cast hrs.trans hsN
    rw [hyi]
    exact mul_le_mul_of_nonneg_left (e2.trans (by gcongr)) hχ
  · have := w852486 (T.fin v) (D.fin v) (D.t v) (hT.fin v) (one_pos.trans_le (D.pos v)) (D.w427449 v)
    rw [hyf]
    simpa only [v481252, Matrix.map_apply, hι] using this


private theorem w735430 {V M w608293 χ L f d w751243 η A' W V₀ w119390 w056814 ε ε₁ ε₂ a H hb : ℝ} (hM : 1 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
    (hL : 0 ≤ L) (w539986 : 0 ≤ w751243) (hH : 0 ≤ H) (hε : 0 < ε) (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (hη : η = ε₁ * (hb + 1)) (hW : hb ≤ W) (w752705 : W ≤ a * (H + 1)) (w626069 : w119390 ≤ w056814)
    (e1 : w751243 * ε₁ * a ≤ ε / 3) (e2 : ε₂ ≤ ε / 3) (w694113 : ε₂ * (ε₁ + w751243) * a ≤ ε / 3) (w033666 : ε₂ * w751243 * d ≤ ε)
    (h : V ≤ M * ((w608293 + χ * L) / f + w751243 * η) + A' + (V₀ + ε₂ * (H + 1) + w119390) + ε₂ * (η + w751243 * (W + L + 1))) :
    V ≤ V₀ + M * ((w608293 + (χ + ε) * L) / f + ε * H) +
      (M * (w751243 * ε₁ * (a + 1)) + A' + ε₂ + w056814 + ε₂ * (ε₁ + w751243) * (a + 1)) := by
  have w646646 : 0 ≤ M := by linarith
  have w747348 : η ≤ ε₁ * (a * (H + 1) + 1) := by
    rw [hη]; exact mul_le_mul_of_nonneg_left (by linarith) h1.le
  have w583709 : w751243 * η ≤ ε / 3 * H + w751243 * ε₁ * (a + 1) := by
    have := mul_le_mul_of_nonneg_left w747348 w539986
    have := mul_le_mul_of_nonneg_right e1 hH
    nlinarith
  have w462446 : M * (w751243 * η) ≤ M * (ε / 3 * H + w751243 * ε₁ * (a + 1)) := mul_le_mul_of_nonneg_left w583709 w646646
  have w810668 : ε₂ * (H + 1) ≤ M * (ε / 3) * H + ε₂ := by
    have := mul_le_mul_of_nonneg_right e2 hH
    have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
    linarith
  have w623347 : ε₂ * (η + w751243 * (W + 1)) ≤ M * (ε / 3) * H + ε₂ * (ε₁ + w751243) * (a + 1) := by
    have c1 : w751243 * (W + 1) ≤ w751243 * (a * (H + 1) + 1) := mul_le_mul_of_nonneg_left (by linarith) w539986
    have c2 : ε₂ * (η + w751243 * (W + 1)) ≤ ε₂ * ((ε₁ + w751243) * (a * (H + 1) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h2.le
    have w915672 := mul_le_mul_of_nonneg_right w694113 hH
    have w905775 : ε / 3 * H ≤ M * (ε / 3) * H := by
      have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
      linarith
    nlinarith
  have w355749 : ε₂ * w751243 * L ≤ M * (ε * L / f) := by
    have c1 : ε₂ * w751243 ≤ ε / f := by
      rw [le_div_iff₀ hf]
      exact (mul_le_mul_of_nonneg_left hfd (by positivity)).trans w033666
    have c2 : ε₂ * w751243 * L ≤ ε * L / f := by
      have := mul_le_mul_of_nonneg_right c1 hL
      rwa [div_mul_eq_mul_div] at this
    have : 0 ≤ (M - 1) * (ε * L / f) := mul_nonneg (by linarith) (by positivity)
    linarith
  have w331617 : (w608293 + (χ + ε) * L) / f = (w608293 + χ * L) / f + ε * L / f := by ring
  rw [w331617]
  nlinarith

private theorem small {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : ∃ e > 0, e * x ≤ y :=
  ⟨y / (x + 1), by positivity, by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith⟩

theorem w557770 (pl : w110534) (w097175 : w076735) (ch : w527779) (core : w448923) (ar : w132768) :
    w633787 := by
  intro g n hg
  obtain ⟨n₀, n₁, N₀, A₀, h₀, h₁, hodd, A, w870350⟩ := ar g n hg
  refine ⟨N₀, A₀, fun J d m ε hm hε => ?_⟩
  obtain ⟨w751243, w539986, w359813⟩ := core g d N₀ J hg
  obtain ⟨ε₁, p1, e1⟩ := small (x := w751243 * |A₀|) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨ε₂, p2, e2⟩ := small (x := (ε₁ + w751243) * |A₀| + w751243 * d + 1) (y := ε / 3) (by positivity) (by positivity)
  choose P hP using fun s => w097175 d s ε₁ p1
  obtain ⟨A', hc⟩ := w359813 m hm
  refine ⟨m * (m - 1) / 2 * (w751243 * ε₁ * (|A₀| + 1)) + A' + ε₂ +
    (∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A J m s p.1 p.2 ε₂|) + ε₂ * (ε₁ + w751243) * (|A₀| + 1), ?_⟩
  intro F K _ _ _ _ _ _ C hd hgen
  obtain ⟨Y, s, b, e, V, w387345, hV, w495259⟩ := w870350 F K C hgen
  refine ⟨Y, s, b, V, ⟨w387345.branch, ⟨w387345.branch.inj, w387345.ne, w387345.w050415⟩, w387345.rat.1, w387345.card⟩, w387345.height, hV, ?_⟩
  intro E _ _ _ R N f γ γ' hFE hR hli w217862 hno
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [w217862, ((ch K Y).1 g m hgen hg hm).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨p, hp, r, u, w477261, hmo⟩ := hP s F hd b ⟨w387345.branch.inj, w387345.ne, w387345.w050415⟩
  have w055743 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := w477261.1; omega)
    (by positivity) w387345 hmo (w495259 J m hm r p.1 p.2 u w477261 ε₂ p2) hR w217862 hno
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have w304552 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have w626069 : A J m s p.1 p.2 ε₂ ≤ ∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A J m s p.1 p.2 ε₂| := by
    refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |A J m s p.1 p.2 ε₂|)
      (fun _ _ => abs_nonneg _) hp).trans ?_)
    exact Finset.single_le_sum (f := fun s => ∑ p ∈ P s, |A J m s p.1 p.2 ε₂|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by have := w387345.card; omega))
  have x1 : 0 ≤ ε₂ * (w751243 * d) := by positivity
  have w838305 : 0 ≤ ε₂ * ((ε₁ + w751243) * |A₀|) := by positivity
  have fin := w735430 (M := m * (m - 1) / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 w539986 hH hε p1 p2 rfl w387345.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) w626069 (by linarith) (by linarith)
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin


end w439130.w893729.v010040
