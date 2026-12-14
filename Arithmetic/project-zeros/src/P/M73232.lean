module

public import P.M09698
public import P.M50558
import P.M07136
import P.M67432
import P.M67128
import P.M07097
import P.M12300
import P.M88122
import P.M99878
import P.M10674
import P.M07851
import P.M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w096848

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

namespace w423918

theorem w218451 (sc : w816080) {t : ℝ} (ht : sc.T ≤ t) : 6 / t ≤ w648824.v670591 sc 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  set s : ℝ := sc.T ^ ((1 : ℝ) / 9) with w039754
  have hs0 : 0 < s := Real.rpow_pos_of_pos w404670 _
  have w978624 : s ^ (9 : ℕ) = sc.T := by
    rw [w039754, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have w032394 : w648824.v670591 sc 2 = s⁻¹ := by
    rw [w648824.v670591, Real.rpow_neg w404670.le, w039754]
    norm_num
  have w447567 : (3 / 2 : ℝ) ≤ s := by
    by_contra h
    push_neg at h
    have w004267 : s ^ (9 : ℕ) < (3 / 2 : ℝ) ^ (9 : ℕ) := pow_lt_pow_left₀ h hs0.le (by norm_num)
    rw [w978624] at w004267
    norm_num at w004267
    linarith
  have w735523 : (6 : ℝ) ≤ s ^ (8 : ℕ) := by
    have w376869 : (3 / 2 : ℝ) ^ (8 : ℕ) ≤ s ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) w447567 8
    norm_num at w376869
    linarith
  have w846707 : 0 < t := by linarith
  rw [w032394, div_le_iff₀ w846707]
  have h1 : s ^ (8 : ℕ) = s⁻¹ * s ^ (9 : ℕ) := by
    field_simp
  have h2 : s⁻¹ * s ^ (9 : ℕ) ≤ s⁻¹ * t := mul_le_mul_of_nonneg_left (by rw [w978624]; exact ht) (inv_nonneg.2 hs0.le)
  linarith

theorem w133277 {A : v746865} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : w032032 u (R / t)) : (t • u).v311397 (R : ℝ≥0) = t • u := by
  have w846707 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply w560912.ext
  funext a
  rw [w560912.w664324, w560912.w927538 (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ w846707, neg_mul, div_mul_cancel₀ _ w846707.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) w846707

theorem w397389 {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {a b : ℤ} (ha0 : 0 ≤ a) (w158765 : a ≤ 2)
    (w055743 : 0 ≤ b) (hb2 : b ≤ 2) (h : ((a : ℤ) : w637941 P) = ((b : ℤ) : w637941 P)) : a = b := by
  have e : ∀ c : ℤ, ((c : ℤ) : w637941 P) = algebraMap (ZMod (P : ℕ)) (w637941 P) (c : ZMod (P : ℕ)) :=
    fun c => (map_intCast _ c).symm
  rw [e a, e b] at h
  have h' := (algebraMap (ZMod (P : ℕ)) (w637941 P)).injective h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b (P : ℕ)).1 h'
  have hz : b - a = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd hd ?_
    have : |b - a| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have w382981 : (7 : ℤ) ≤ (P : ℕ) := by exact_mod_cast h7
    linarith
  linarith

end w423918

open w423918

open Classical in
theorem w354379 : ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (t : ℝ≥0) (R : ℕ), sc.T ≤ t → (t : ℝ) ≤ g.β * sc.T → (t : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ {Γ : Type} [Fintype Γ] (z : Fin 3 → w889322 w Γ) {o : ℝ}, 0 ≤ o → o ≤ 1 → (∀ i, v477383.w790130 (z i) (R / t) o) →
    ∀ {D : ℝ}, (∀ i, v477383.v542217 (z i) (R / t) D o) → D ≤ sc.G ^ 20 →
    ∀ X : w131897 → Γ, w369767 X → sc.ω.w953472 (1 / 16) fun P => 7 ≤ (P : ℕ) →
      ∀ (y : Fin 3 → (w.core P).W'.M.F) (z' : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F),
        (∀ i, (y i).v463997 = 0) →
        z' ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 0 → z' ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 1 →
        z' ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 2 →
        dist (w.A.w420401 P ((v477383.w482450 w999859 (1, 0) t R z).Y X))
          ((w.core P).v133105 ((3 * t)⁻¹ • v812354 (P : ℕ) {((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))),
            ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ))))} z' OnePoint.infty)) ≤
          ∑ i, dist (w.A.w420401 P ((z i).Y X)) ((w.core P).v133105 (y i)) + 2 * o + w648824.v670591 sc 2 := by
  classical
  refine ⟨460, ?_⟩
  intro w sc g hE t R w421401 w959106 w733085 w889387 Γ _ z o w116903 w122121 w484762 D w201816 w536993 X hX
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have w417284 : (1 : ℝ) ≤ sc.G := by linarith
  have w736210 : (0 : ℝ) < sc.G := by linarith
  have w846707 : (0 : ℝ) < t := by linarith
  have w217079 : (0 : ℝ≥0) < t := by exact_mod_cast w846707
  have w504284 : (t : ℝ) ≤ sc.G ^ 2 := by
    have h1 : (t : ℝ) * sc.G ^ 2 ≤ sc.G ^ 2 * sc.G ^ 2 := by
      have := w733085.trans w889387
      nlinarith
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hz : ∀ i, w.v090508 ((z i).Y X) (R / t) D o := fun i => w201816 i X hX
  choose u hu hud using hz
  have hr : ∀ i, ∃ y' : w.A.M.F, w.A.w152852 y' ∧ w510657 y' 1 (t * (R / t) + 2 * 1) ∧ w.d.D y' ≤ t * D ∧
      dist y' (t • u i) ≤ 2 * 1 := by
    intro i
    obtain ⟨y', h1, h2, h3, h4, -, -, -⟩ :=
      w483996.w905795 w.w727006 ((hu i).smul w.w727006 t) one_pos
    exact ⟨y', h1, h2, h3, h4⟩
  choose w882505 hfin w113729 hD hdu using hr
  have w666650 : (t : ℝ) * (R / t) = R := by field_simp
  have w833458 : ∀ i, w904492.w327685 (w882505 i) (R + 2) := by
    intro i
    obtain ⟨m1, w066881, w894543⟩ := w113729 i
    rw [w666650] at w066881 w894543
    refine ⟨fun a => by simpa using m1 a, ?_, ?_⟩
    · convert w066881 using 2
      push_cast
      ring
    · apply w894543
      push_cast
      linarith
  have w441784 : ∀ i, dist (w882505 i) (t • (z i).Y X) ≤ t * o + 2 := by
    intro i
    calc dist (w882505 i) (t • (z i).Y X) ≤ dist (w882505 i) (t • u i) + dist (t • u i) (t • (z i).Y X) :=
          dist_triangle _ _ _
      _ ≤ 2 * 1 + t * o := by
          rw [w357961.w903466.v039638]
          exact add_le_add (hdu i) (mul_le_mul_of_nonneg_left (hud i) t.2)
      _ = t * o + 2 := by ring
  have w000056 : ∀ i, dist (w904492.w381057 R (t • (z i).Y X)) (w882505 i) ≤ t * o + 3 := by
    intro i
    set x := t • (z i).Y X with hx
    have e1 : dist (x.v311397 (R : ℝ≥0)) (w904492.w381057 R x) ≤ 1 := by
      have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos (x.v311397 (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h1
      exact h1
    have w005232 : (t • u i).v311397 (R : ℝ≥0) = t • u i := w133277 w217079 (hu i).range
    have e2 : dist (x.v311397 (R : ℝ≥0)) (t • u i) ≤ t * o := by
      calc dist (x.v311397 (R : ℝ≥0)) (t • u i) = dist (x.v311397 (R : ℝ≥0)) ((t • u i).v311397 (R : ℝ≥0)) := by
            rw [w005232]
        _ ≤ dist x (t • u i) := by simpa using (w560912.w743507 (R : ℝ≥0)).dist_le_mul x (t • u i)
        _ = t * dist ((z i).Y X) (u i) := by rw [hx, w357961.w903466.v039638]
        _ ≤ t * o := by rw [dist_comm]; exact mul_le_mul_of_nonneg_left (hud i) t.2
    have w791086 : dist (w904492.w381057 R x) (x.v311397 (R : ℝ≥0)) ≤ 1 := by rw [dist_comm]; exact e1
    have w694113 : dist (t • u i) (w882505 i) ≤ 2 * 1 := by rw [dist_comm]; exact hdu i
    have w033666 := dist_triangle4 (w904492.w381057 R x) (x.v311397 (R : ℝ≥0)) (t • u i) (w882505 i)
    linarith
  have hcop : IsCoprime (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 := isCoprime_one_left
  have w325487 : ∀ v, v477383.w004295 ((![0, 1, 2] : Fin 3 → ℤ) v) 0 0 * (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 +
      v477383.w004295 ((![0, 1, 2] : Fin 3 → ℤ) v) 0 1 * (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 ≠ 0 := by
    intro v
    simp [v477383.w004295]
  set E := w348812 (fun v => v477383.w004295 ((![0, 1, 2] : Fin 3 → ℤ) v)) (fun v => v477383.w734484 _)
    (v477383.w318072 w999859) w882505 (R + 2) w833458 with w730890
  have w114994 : E.w932892 (v385319 ((1 : ℤ), (0 : ℤ))) :=
    w192740 (fun v => v477383.w734484 _) (v477383.w318072 w999859) hcop w325487 w882505 (R + 2) w833458
  have w190203 : v385319 ((1 : ℤ), (0 : ℤ)) ≠ 0 := w114994.1
  have hF : E.v565840.v892529 (v385319 ((1 : ℤ), (0 : ℤ))) = E.v892529 (v385319 ((1 : ℤ), (0 : ℤ))) := w904492.v999155.w775319 E w114994
  set w465394 := v477383.w143472 w999859 t R z X with w076856
  have w110546 := w904492.w477901 w465394 E rfl (v385319 ((1 : ℤ), (0 : ℤ))) w190203
  have w469865 : ∑ v, dist (w465394.z v) (E.z v) ≤ 3 * (t * o + 3) := by
    calc ∑ v, dist (w465394.z v) (E.z v) ≤ ∑ _v : Fin 3, ((t : ℝ) * o + 3) := Finset.sum_le_sum fun v _ => w000056 v
      _ = 3 * (t * o + 3) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  set S : ℝ := sc.G ^ 23 with hS
  have w005050 : (100 : ℝ) ≤ sc.G := by linarith
  have w707638 : sc.G ≤ S := le_self_pow₀ w417284 (by norm_num)
  have w436233 : sc.G ^ 5 ≤ S := pow_le_pow_right₀ w417284 (by norm_num)
  have w199188 : 3 * sc.G ^ 22 ≤ S := by
    have : sc.G ^ 23 = sc.G * sc.G ^ 22 := by ring
    rw [hS, this]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have w088852 : (100 : ℝ) ≤ S := w005050.trans w707638
  have w386953 : 1 / S ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hH : ∀ v, v232916 (v477383.w004295 ((![0, 1, 2] : Fin 3 → ℤ) v)) ≤ 2 := by
    intro v
    unfold v232916
    refine Finset.sup_le fun q _ => ?_
    rcases q with ⟨i, j⟩
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [v477383.w004295]
  have w463900 : Real.log ((2 : ℕ) : ℝ) ≤ S := by
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    push_cast
    linarith
  have hρ : ((3 : ℕ) : ℝ) * ((R + 2 : ℕ) : ℝ) ≤ S := by
    push_cast
    have w394784 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ w417284
    have w004267 : 9 * sc.G ^ 4 ≤ sc.G ^ 5 := by
      have : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hB : ∑ v, w.d.D (w882505 v) ≤ S := by
    have w313712 : ∀ v, w.d.D (w882505 v) ≤ sc.G ^ 22 := by
      intro v
      refine (hD v).trans ?_
      rcases le_total D 0 with hD0 | hD0
      · have : (t : ℝ) * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos t.2 hD0
        have : (0 : ℝ) ≤ sc.G ^ 22 := by positivity
        linarith
      · have : sc.G ^ 22 = sc.G ^ 2 * sc.G ^ 20 := by ring
        rw [this]
        exact mul_le_mul w504284 w536993 hD0 (by positivity)
    calc ∑ v, w.d.D (w882505 v) ≤ ∑ _v : Fin 3, sc.G ^ 22 := Finset.sum_le_sum fun v _ => w313712 v
      _ = 3 * sc.G ^ 22 := by simp
      _ ≤ S := w199188
  have hΛ : S ^ 20 ≤ sc.ω.Λ := by
    have : S ^ 20 = sc.G ^ 460 := by rw [hS, ← pow_mul]
    rw [this]
    exact hE.w659948
  have w892596 := w920300.w502244.w658928.w482072 w.w727006 sc.ω w088852 w386953
    (fun v => v477383.w004295 ((![0, 1, 2] : Fin 3 → ℤ) v)) (fun v => v477383.w734484 _) (v477383.w318072 w999859) hH hcop
    (by norm_num) w463900 w882505 w833458 hfin hρ hB hΛ
  refine v052466.w953472.mono sc.ω w892596 le_rfl ?_
  intro P _ hQ h7 y z' hy0 w333658 w922698 hz2
  set nd : Fin 3 → OnePoint (w637941 P) := fun v => ((((![0, 1, 2] : Fin 3 → ℤ) v : ℤ) : w637941 P) : OnePoint (w637941 P))
    with hnd
  have w956060 : Function.Injective nd := by
    intro a b hab
    have h := OnePoint.coe_injective hab
    have hν : ∀ v : Fin 3, 0 ≤ (![0, 1, 2] : Fin 3 → ℤ) v ∧ (![0, 1, 2] : Fin 3 → ℤ) v ≤ 2 := by
      intro v; fin_cases v <;> simp
    exact w999859 (w397389 h7 (hν a).1 (hν a).2 (hν b).1 (hν b).2 h)
  have w908846 : ∀ v, w377981 (v477383.w004295 ((![0, 1, 2] : Fin 3 → ℤ) v)) (w904492.v749107 (nd v)) = 0 := by
    intro v
    simp [w377981, v477383.w004295, w904492.v749107, nd]
  have hs' : (OnePoint.infty : OnePoint (w637941 P)) ∉ Set.range nd := by
    rintro ⟨v, w573381⟩
    exact OnePoint.coe_ne_infty _ w573381
  have w706694 : (w904492.v749107 (OnePoint.infty : OnePoint (w637941 P))).1 * (((((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 : ℤ) : w637941 P) =
      (w904492.v749107 (OnePoint.infty : OnePoint (w637941 P))).2 * (((((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 : ℤ) : w637941 P) := by
    simp [w904492.v749107]
  have key := hQ nd w956060 w908846 OnePoint.infty hs' w706694
    (fun s => (w.core P).v133105 (z' (Function.invFun (w357961.w080701.v343061 (P : ℕ)) s)))
  have w893072 : ∀ v, nd v = w357961.w080701.v343061 (P : ℕ)
      ((((![0, 1, 2] : Fin 3 → ℤ) v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := by
    intro v
    simp [w357961.w080701.v343061, nd]
  have w512847 : ∀ v, (w.core P).v133105 (z' (Function.invFun (w357961.w080701.v343061 (P : ℕ)) (nd v))) =
      t • (w.core P).v133105 (y v) := by
    intro v
    rw [w893072 v, Function.leftInverse_invFun (w357961.w080701.v343061 (P : ℕ)).injective, ← Core.w460046]
    congr 1
    fin_cases v
    · simpa using w333658
    · simpa using w922698
    · simpa using hz2
  have hC : (({((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))), ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))),
      ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))} : Finset (OnePoint (ZMod (P : ℕ)))).map
        (w357961.w080701.v343061 (P : ℕ))) = Finset.univ.image nd := by
    ext x
    simp only [Finset.map_insert, Finset.map_singleton, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.exists_fin_zero]
    have e0 : w357961.w080701.v343061 (P : ℕ) ((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 0 := by
      rw [w893072 0]
      have h0 : ((![0, 1, 2] : Fin 3 → ℤ) 0) = 0 := rfl
      rw [h0, Int.cast_zero]
    have e1 : w357961.w080701.v343061 (P : ℕ) ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 1 := by
      rw [w893072 1]
      have h1 : ((![0, 1, 2] : Fin 3 → ℤ) 1) = 1 := rfl
      rw [h1, Int.cast_one]
    have e2 : w357961.w080701.v343061 (P : ℕ) ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 2 := by
      rw [w893072 2]
      have h2 : ((![0, 1, 2] : Fin 3 → ℤ) 2) = 2 := rfl
      rw [h2, Int.cast_ofNat]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [e0, e1, e2]
    tauto
  have w059894 : (w.core P).v133105 (v812354 (P : ℕ) {((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))),
        ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))), ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))} z'
        OnePoint.infty) =
      w926984 (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).v133105 (z' (Function.invFun (w357961.w080701.v343061 (P : ℕ)) s))) OnePoint.infty := by
    rw [← hC]
    unfold v812354 Core.v133105
    rw [w761758]
    rfl
  have hY : (v477383.w482450 w999859 (1, 0) t R z).Y X = (3 * t)⁻¹ • (w465394.v565840.v892529 (v385319 ((1 : ℤ), (0 : ℤ)))).w219048 := by
    show (((3 : ℕ) : ℝ≥0) * t)⁻¹ • _ = _
    rw [Nat.cast_ofNat]
    rfl
  rw [hY, v746865.w817772, Core.w460046, w357961.w903466.v039638, w059894]
  have hA1 : dist (w.A.w420401 P (w465394.v565840.v892529 (v385319 ((1 : ℤ), (0 : ℤ)))).w219048) (w.A.w420401 P (E.v892529 (v385319 ((1 : ℤ), (0 : ℤ)))).w219048)
      ≤ 3 * (t * o + 3) := by
    refine (w586893 P _ _).trans ((w560912.w473092 hm _ _).trans ?_)
    rw [← hF]
    exact w110546.trans w469865
  have w986170 : ∑ v, dist (w.A.w420401 P (w882505 v))
      ((w.core P).v133105 (z' (Function.invFun (w357961.w080701.v343061 (P : ℕ)) (nd v)))) ≤
      ∑ v, ((t : ℝ) * o + 2 + t * dist (w.A.w420401 P ((z v).Y X)) ((w.core P).v133105 (y v))) := by
    refine Finset.sum_le_sum fun v _ => ?_
    rw [w512847 v]
    calc dist (w.A.w420401 P (w882505 v)) (t • (w.core P).v133105 (y v))
        ≤ dist (w.A.w420401 P (w882505 v)) (w.A.w420401 P (t • (z v).Y X)) +
          dist (w.A.w420401 P (t • (z v).Y X)) (t • (w.core P).v133105 (y v)) := dist_triangle _ _ _
      _ ≤ (t * o + 2) + t * dist (w.A.w420401 P ((z v).Y X)) ((w.core P).v133105 (y v)) := by
          refine add_le_add ((w586893 P _ _).trans (w441784 v)) (le_of_eq ?_)
          rw [v746865.w817772, w357961.w903466.v039638]
  have w850081 : ∑ v, ((w.core P).v133105 (z' (Function.invFun (w357961.w080701.v343061 (P : ℕ)) (nd v)))).v463997 = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [w512847 v, w560912.w064075, ((w.core P).w823708 (y v)).2, hy0 v, mul_zero]
  rw [w850081, abs_zero, add_zero] at key
  have hK := hA1
  set A₀ := ∑ i, dist (w.A.w420401 P ((z i).Y X)) ((w.core P).v133105 (y i)) with hA₀
  have w671926 : 0 ≤ A₀ := Finset.sum_nonneg fun i _ => dist_nonneg
  have w344415 : ∑ v, ((t : ℝ) * o + 2 + t * dist (w.A.w420401 P ((z v).Y X)) ((w.core P).v133105 (y v))) =
      3 * (t * o + 2) + t * A₀ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have w446516 : dist (w.A.w420401 P (w465394.v565840.v892529 (v385319 ((1 : ℤ), (0 : ℤ)))).w219048)
      (w926984 (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).v133105 (z' (Function.invFun (w357961.w080701.v343061 (P : ℕ)) s))) OnePoint.infty) ≤
      3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16 := by
    have := dist_triangle (w.A.w420401 P (w465394.v565840.v892529 (v385319 ((1 : ℤ), (0 : ℤ)))).w219048)
      (w.A.w420401 P (E.v892529 (v385319 ((1 : ℤ), (0 : ℤ)))).w219048)
      (w926984 (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).v133105 (z' (Function.invFun (w357961.w080701.v343061 (P : ℕ)) s))) OnePoint.infty)
    linarith
  have w032394 := w218451 sc w421401
  have hcoe : (((3 * t)⁻¹ : ℝ≥0) : ℝ) = (3 * (t : ℝ))⁻¹ := by push_cast; ring
  rw [hcoe]
  have e : (3 * (t : ℝ))⁻¹ * (3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16) =
      2 * o + A₀ / 3 + (5 + 1 / 48) / t := by
    field_simp
    ring
  have w911673 : (5 + 1 / 48 : ℝ) / t ≤ 6 / t := div_le_div_of_nonneg_right (by norm_num) w846707.le
  calc (3 * (t : ℝ))⁻¹ * dist _ _ ≤ (3 * (t : ℝ))⁻¹ * (3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16) :=
        mul_le_mul_of_nonneg_left w446516 (by positivity)
    _ = 2 * o + A₀ / 3 + (5 + 1 / 48) / t := e
    _ ≤ A₀ + 2 * o + w648824.v670591 sc 2 := by linarith

end w920300.Filter.w096848
