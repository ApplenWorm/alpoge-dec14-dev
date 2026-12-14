import P.M82182
import P.M92966
import P.M43486

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w632733.w779333
open Matrix w581521.W.w249835
open W (w134706)
theorem w639362 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {n : ℕ} (_ : n ≤ w608293) : w399838.w447439.w497977 (w399838.A 30 w608293) fun x => (n + 1) * (x ^ (1 + n ^ 2 + n) * (n + 1) ^ n * 1) + x := by
  repeat' first | (with_reducible first | apply w399838.w447439.v180813 w774495 | apply w399838.w447439.pm w774495 | apply w399838.w447439.w857491 w774495 | exact w399838.w447439.w835813 w774495 | exact w399838.w447439.v527400 w774495 | exact w399838.w447439.v638756 w774495 | exact w399838.w447439.w042049 w774495 | apply w399838.w447439.w153357 w774495 | apply w399838.w693945.w249014 w774495 | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | (apply w399838.w693945.v381367; assumption) | assumption) | exact w399838.w693945.w220534 w774495 (by decide)
theorem w981662 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {n c₁ : ℕ} (_ : n ≤ w608293) (_ : c₁ ≤ w608293) : w399838.w447439.w497977 (w399838.A 30 w608293) fun V => V * V ^ n ^ 2 * (V * (V * V + 1) + 1) ^ n +
    ((V + V * (V * V + 1) + V ^ (n + 1) + w462446 n V + 2) ^ c₁ + V) + (V * (V * V + 1) + (V * (V * V + 1) + V * (V * (V * (V * V))))) := by
  simp only [w462446, w747348]
  repeat' first | (with_reducible first | apply w399838.w447439.v180813 w774495 | apply w399838.w447439.pm w774495 | apply w399838.w447439.w857491 w774495 | exact w399838.w447439.w835813 w774495 | exact w399838.w447439.v527400 w774495 | exact w399838.w447439.v638756 w774495 | exact w399838.w447439.w042049 w774495 | apply w399838.w447439.w153357 w774495 | apply w399838.w693945.w249014 w774495 | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | (apply w399838.w693945.v381367; assumption) | assumption) | exact w399838.w693945.w220534 w774495 (by decide)
end w581521.w632733.w779333
namespace w581521.w632733.w779333
open Matrix w581521.W.w249835
open W (w134706)
theorem w740368 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {n c₁ : ℕ} (h0 : n ≤ w608293) (h1 : c₁ ≤ w608293) : ∃ c ≤ w399838.A 32 w608293, w399838.w447439.w236842 (fun _ : True => v952775 n c₁) c := by
  obtain ⟨a, s₁, ha⟩ := w399838.w447439.w391192 w774495 (w639362 w774495 h0)
  obtain ⟨b, s₂, hb⟩ := w399838.w447439.w391192 w774495 (w981662 w774495 h0 h1)
  beta_reduce at ha hb
  refine ⟨a * b, w399838.w693945.v665522 w774495 s₁ s₂, fun Δ B w858269 => ?_⟩
  clear s₁ s₂
  have d0 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have h1 := ha (Δ + B + 2) (by linarith)
  have h2 : (w476996 n Δ : ℝ) ≤ (n + 1) * ((Δ + B + 2) ^ (1 + n ^ 2 + n) * (n + 1) ^ n * 1) := by
    have : (Δ : ℝ) + 1 ≤ Δ + B + 2 := by linarith
    rw [w476996]; push_cast; gcongr
  have h3 : (0 : ℝ) ≤ w476996 n Δ := Nat.cast_nonneg _
  exact ⟨(Δ + B + 2) ^ a, by linarith, by linarith, (hb _ (by linarith)).trans_eq (pow_mul _ _ _).symm⟩
end w581521.w632733.w779333
namespace w581521.w632733.w779333
open Matrix w581521.w632733.K
open W (w134706 v413262 w241030 v426578 v778588)
set_option maxSynthPendingDepth 3 in
theorem w893222 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w059037 : w363655) (pr : w926680.w487890) {n : ℕ} (h0 : n ≤ w608293) (li : ∃ c ≤ w608293, w399838.w447439.w236842 (fun h : W.w193504 => h n) c) :
    ∃ c ≤ w399838.A 32 w608293, w399838.w447439.w236842 (fun h : W.w111948 => h n) c := by
  obtain ⟨c₁, h1, li⟩ := li
  obtain ⟨c, h2, nu⟩ := w740368 w774495 h0 h1
  replace li := fun D => li D
  replace nu := fun D => nu D
  refine ⟨c, h2, fun D r M w z Δ w807418 w894099 E r' u β Q S B w858269 hβ hQ w302158 w542239 sp hS => ?_⟩
  clear h2
  obtain ⟨cd, ch⟩ := ex w059037 hβ
  obtain ⟨-, M0, w654583, w579066, wr'⟩ := E.pos
  have en : v426578 D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans w807418
  have w665339 := fun J => (pr D M w r z β J M0 w654583 E.w357546 hβ).1
  have hΔ : Δ * M ^ D.n ^ 2 * w ^ v426578 D ≤ (Δ + 1) ^ (1 + n ^ 2 + n) := by
    rw [pow_add, pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul Δ.le_succ ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos
      (Nat.pow_le_pow_left w807418 2)))) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right Δ.succ_pos en))
  have w512847 : (v426578 D + 1) * ((Δ + 1) ^ (1 + n ^ 2 + n) * (v426578 D + 1) ^ v426578 D * 1) ≤ w476996 n Δ :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right n.succ_pos en))))
  have eZ : v426578 D + 1 ≤ w476996 n Δ := (Nat.le_mul_of_pos_right _ (by positivity)).trans w512847
  have w517678 : Δ + 1 ≤ w476996 n Δ := ((Nat.le_self_pow (by omega) _).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
    ((mul_one _).ge.trans (Nat.le_mul_of_pos_left _ (by omega))))).trans w512847
  obtain ⟨V, w098575, w555645, hV⟩ := nu Δ B w858269
  obtain ⟨V₀, w801066, w563117, w846249⟩ := nu Δ 0 le_rfl
  generalize w476996 n Δ = Z at w512847 eZ w517678 w098575 w801066
  have w539138 : w ≤ Z := by omega
  have rZ : r ≤ Z := by omega
  have w277002 : ∀ V : ℝ, 0 ≤ V → 0 ≤ w462446 n V := fun V h => by unfold w462446 w747348; positivity
  have w764055 : Z * (Z * Z + 1) + (Z * (Z * Z + 1) + Z * (Z * (Z * (Z * Z)))) ≤ Q := le_trans (Nat.cast_le (α := ℝ).1 (by
    have := w277002 V₀ w563117
    rw [add_zero] at w846249
    push_cast
    exact le_trans (by gcongr) ((le_add_of_nonneg_left (by positivity)).trans w846249))) hQ
  have mZ : w * (v426578 D + 1) + 1 ≤ Z * Z + 1 := by gcongr
  have m0 : 0 < w * (v426578 D + 1) + 1 := Nat.succ_pos _
  have w078149 := Nat.mul_le_mul w539138 mZ
  have w084578 : w * Z ≤ Z * (Z * Z + 1) := Nat.mul_le_mul w539138 ((Nat.le_mul_self Z).trans (Nat.le_succ _))
  choose! t t0 ht using fun y m => (hS y m).1.2
  obtain ⟨I, hI⟩ := E.w729444 β hβ _ (w964983.P.w350410 (D := D))
  obtain ⟨d, d1, G, g1, ⟨x, hx, g2⟩, w731638⟩ := v477196 ch E w302158 (fun y m => ⟨t0 y m, fun i => W.w249835.mono (ht y m i) w555645⟩) hΔ w512847 (by omega) w098575 en hI
    rZ eZ fun J => (w665339 J).1.1
  have w451517 := Nat.mul_le_mul w539138 (Nat.mul_le_mul w539138 d1)
  have w338389 : ∀ i, D.w387038 M _ (u · i) := fun i => (sp _).2 ⟨Pi.single i 1, fun y _ => (single_one_dotProduct i _).symm⟩
  have w293545 := E.dim M _ _ _ M0 w338389 w542239
  have w105420 := w858269.trans w555645
  have w321856 : ∀ {a : ℕ}, a ≤ Z → (a : ℝ) ≤ V := fun h => (Nat.cast_le.2 h).trans w098575
  have w844658 : 1 ≤ V := Nat.cast_one.symm.trans_le (w321856 (by omega))
  have w575652 : ((w * (v426578 D + 1) + 1 : ℕ) : ℝ) ≤ V * V + 1 := (Nat.cast_le.2 mZ).trans (by push_cast; gcongr)
  have w806917 : ((w * (w * (v426578 D + 1) + 1) : ℕ) : ℝ) ≤ V * (V * V + 1) := (Nat.cast_le.2 w078149).trans (by push_cast; gcongr)
  have w919233 : (r' : ℝ) ≤ V * V ^ n ^ 2 * (V * (V * V + 1) + 1) ^ n := (Nat.cast_le.2 w293545).trans (by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_succ]
    exact mul_le_mul (mul_le_mul (w321856 (by omega)) ((pow_le_pow_left₀ (by positivity) (w321856 (by omega)) _).trans (pow_le_pow_right₀ w844658
      (Nat.pow_le_pow_left w807418 2))) (by positivity) w105420) ((pow_le_pow_left₀ (by positivity) (add_le_add w806917 le_rfl) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) en)) (by positivity) (by positivity))
  have p1 : 0 ≤ V * (V * (V * w747348 (n + 2) V + V)) := by unfold w747348; positivity
  have p2 : B ≤ (V * V + 1) * V := w555645.trans (le_mul_of_one_le_left w105420 (le_add_of_nonneg_left (by positivity)))
  have L : ∀ (κ : Type) [Fintype κ] (h g : w295602 D.n ℝ → κ → ℂ) (k' : ℕ), (Fintype.card κ : ℝ) ≤ V ^ (n + 1) →
      w * (w * (v426578 D + 1) + 1) + w * k' ≤ Q → (∀ j, v785579 M w k' S t (g · j) (w462446 n V) ∧ D.w387038 M (w * (w * (v426578 D + 1) + 1)) (h · j)) →
      (∀ y ∈ D.X, ∃ i, h y i ≠ 0 ∧ ∀ l, g y l * h y i = g y i * h y l) → (∃ y ∈ D.X, ∃ i, g y i ≠ 0) → ∃ lam : ℂ, lam ≠ 0 ∧
        ∀ y ∈ S, ∀ s : ℂ, (∀ i, w134706 B (s * u y i)) → ∀ j, w134706 ((Δ + B + 2) ^ c) (s * (lam * h y j)) := fun κ _ h g k' a1 a2 a3 w560602 ⟨y, hy, i, w531508⟩ => by
    have e := (Fintype.equivFin κ).symm
    obtain ⟨lam, a, w702372, l1, w079641⟩ := li D r M w z Δ w807418 w894099 E _ r' _ u (fun y j => h y (e j)) (fun y j => g y (e j)) (w * k') S _ (w277002 V w105420)
      ⟨w302158.1, fun k l => w302158.2 k (l.trans a2)⟩ w338389 w542239 (fun j => ⟨(a3 _).1.1, (sp _).1 (a3 _).2⟩) (fun y hy => by
        obtain ⟨i, w747348, w583709⟩ := w560602 y hy
        obtain ⟨i, rfl⟩ := e.surjective i
        exact w248185 (i := i) w747348 fun l => w583709 _) ⟨y, hy, fun o => w531508 ((congrArg _ (e.apply_symm_apply i)).symm.trans (congrFun o _))⟩
      fun y m => ⟨(hS y m).2.imp_right (Exists.imp fun s => And.imp_right fun k i => W.w249835.mono (k i) (p2.trans (le_add_of_nonneg_left p1))),
        fun o => ⟨o, _, pow_ne_zero k' (t0 y m), fun j => (a3 _).1.2 y m⟩⟩
    refine ⟨lam, w702372, fun y m s hs j => ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [w079641 y (w302158.1 m) j, ← smul_eq_mul, ← dotProduct_smul]
    have := w277002 V w105420
    have := w321856 (a := Δ) (by omega)
    exact W.w249835.mono (v580090 (l1 j) (u := s • u y) hs) (le_trans (add_le_add w919233 (add_le_add (by gcongr) w555645))
      ((le_add_of_nonneg_right (by positivity)).trans hV))
  have w488112 : ∀ y ∈ D.X, ∃ i, z y i ≠ 0 := fun y hy => Function.ne_iff.1 fun o => let ⟨J, w513829⟩ := E.w729444 β hβ y hy
    w513829 (det_eq_zero_of_column_eq_zero 0 fun j => congrFun o (J j))
  have w001209 : ∀ i, D.w387038 M (w * (w * (v426578 D + 1) + 1)) fun y => z y i ^ (w * (v426578 D + 1) + 1) := fun i => by
    rw [mul_comm w]; exact w638585 (E.w357546 i) _
  obtain ⟨l₁, n₁, h₁⟩ := L (Fin r) (fun y i => z y i ^ (w * (v426578 D + 1) + 1)) (fun y i => z y i ^ (w * (v426578 D + 1) + 1)) (w * (v426578 D + 1) + 1)
    (by rw [Fintype.card_fin]; exact (w321856 rZ).trans (le_self_pow₀ w844658 n.succ_ne_zero)) (by omega) (fun i => ⟨⟨w001209 i, fun y m => by
      rw [← mul_pow]
      exact W.w249835.mono (W.w249835.pow (ht y m i) _) ((mul_le_mul w575652 w555645 w858269 (by positivity)).trans (le_add_of_nonneg_left p1))⟩, w001209 i⟩)
    (fun y hy => (w488112 y hy).imp fun i o => ⟨pow_ne_zero _ o, fun l => mul_comm _ _⟩) ⟨x, hx, (w488112 x hx).imp fun i o => pow_ne_zero _ o⟩
  obtain ⟨l₂, n₂, h₂⟩ := L (Fin (v426578 D + 1) → Fin r) (fun y J => v778588 D β (fun x => z x ∘ J) y ^ w) (fun y J => G J y ^ w) (w * d) (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      exact (pow_le_pow_left₀ (by positivity) (w321856 rZ) _).trans (pow_le_pow_right₀ w844658 (by omega))) (by omega)
    (fun J => ⟨((g1 J).pow w).mono ((mul_le_mul_of_nonneg_right (w321856 w539138) (by unfold w747348; positivity)).trans
      (le_add_of_nonneg_right (by positivity))), w638585 (w665339 J) w⟩)
    (fun y hy => (E.w729444 β hβ y hy).imp fun J o => ⟨pow_ne_zero _ o, fun J' => by rw [← mul_pow, ← mul_pow, w731638 J' J y hy]⟩)
    ⟨x, hx, I, pow_ne_zero _ g2⟩
  refine ⟨l₂ / l₁, hβ, div_ne_zero n₂ n₁, S, w302158, fun y m => ?_⟩
  obtain ⟨-, s, s0, hs⟩ := (hS y m).2
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (s * l₁) m0
  refine ⟨l, fun o => mul_ne_zero s0 n₁ (by rw [← hl, o, zero_pow m0.ne']), fun i => v485831 m0 (by positivity) ?_, fun J => ?_⟩
  · rw [mul_pow, hl, mul_assoc]
    exact h₁ y m s hs i
  · rw [hl, mul_assoc, ← mul_assoc l₁, mul_div_cancel₀ _ n₁]
    exact h₂ y m s hs J
end w581521.w632733.w779333
namespace w581521.w632733
open Matrix MvPolynomial
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473 w831040 w043453 w747304 w751762 w895720
theorem w922071 (w019052 : w363655) (n₀ : ℕ) : w399838.w447439.w236842 (fun h : W.w193504 => h n₀) (2 * (2 + n₀ ^ 2 + n₀) + 2) := by
  intro D r M w z Δ w547519 w953645 hE k r' n u h g k' S B hB0 hS hu hli hg w922449 hgne hH
  have hM : 0 < M := hE.pos.2.1
  have hde : v426578 D ≤ D.n := by
    obtain ⟨β, hβ⟩ := (w019052 D).1
    simpa using hβ.1.fintype_card_le_finrank
  have hr' : r' ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ v426578 D := hE.dim M k r' (fun i y => u y i) hM hu hli
  have w295084 : ∀ j, D.w387038 M k' (g · j) := fun j => (hg j).1
  choose w141433 w824370 using fun j => (hg j).2
  let H : w295602 D.n ℝ → Fin n → ℂ := fun y j => w141433 j ⬝ᵥ u y
  have w368621 : ∀ j, D.w387038 M k (H · j) := fun j => w862352 hu (w141433 j)
  have w386711 : ∀ y ∈ D.X, h y = H y := fun y hy => funext fun j => w824370 j y hy
  have w613953 : ∀ y ∈ D.X, H y ≠ 0 := fun y hy => w386711 y hy ▸ (w922449 y hy).1
  have hgs : ∀ y ∈ D.X, ∃ t : ℂ, ∀ i, g y i = t * H y i := fun y hy => by
    obtain ⟨t, ht⟩ := (w922449 y hy).2
    exact ⟨t, fun i => by rw [ht, w386711 y hy]; rfl⟩
  have w905690 : ∀ y : S, ∃ t : ℂ, t ≠ 0 ∧ ∀ l, w134706 B (t * u y l) := fun y => (hH y y.2).1.2
  have w111155 : ∀ y : S, ∃ t : ℂ, (g y ≠ 0 → t ≠ 0) ∧ ∀ j, w134706 B (t * g y j) := by
    intro y
    by_cases hy : g y = 0
    · exact ⟨0, fun h' => absurd hy h', fun j => by simpa using (w249835.v665726 : w134706 B 0)⟩
    · obtain ⟨_, t, ht, ht'⟩ := (hH y y.2).2 hy
      exact ⟨t, fun _ => ht, ht'⟩
  choose w592866 w371177 w905690 using w905690
  choose tg w489076 w111155 using w111155
  let R : (S × Fin n × Fin n) → (Fin n × Fin r') → ℂ := fun p q =>
    (if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (w592866 p.1 * u p.1 q.2) -
    (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (w592866 p.1 * u p.1 q.2)
  have w184270 : ∀ p q, w134706 (B + B) (R p q) := by
    intro p q
    show w134706 (B + B) ((if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (w592866 p.1 * u p.1 q.2) -
      (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (w592866 p.1 * u p.1 q.2))
    by_cases h1 : q.1 = p.2.2 <;> by_cases h2 : q.1 = p.2.1
    · have e : p.2.1 = p.2.2 := h2.symm.trans h1
      rw [if_pos h1, if_pos h2, e, sub_self]; exact w249835.v665726
    · rw [if_pos h1, if_neg h2, zero_mul, sub_zero]; exact w249835.mul (w111155 _ _) (w905690 _ _)
    · rw [if_neg h1, if_pos h2, zero_mul, zero_sub]
      simpa using w249835.w524161 (w249835.mul (w111155 p.1 p.2.2) (w905690 p.1 q.2)) 1
    · rw [if_neg h1, if_neg h2, zero_mul, sub_zero]; exact w249835.v665726
  let V : ((Fin n × Fin r') → ℂ) → w295602 D.n ℝ → Fin n → ℂ := fun x y j => ∑ l, x (j, l) * u y l
  have w233471 : ∀ p x, R p ⬝ᵥ x =
      tg p.1 * w592866 p.1 * (g p.1 p.2.1 * V x p.1 p.2.2 - g p.1 p.2.2 * V x p.1 p.2.1) := by
    intro p x
    simp only [R, V, dotProduct, Fintype.sum_prod_type_right, sub_mul, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  let x₀ : (Fin n × Fin r') → ℂ := fun q => w141433 q.1 q.2
  have hx₀ : ∀ p, R p ⬝ᵥ x₀ = 0 := by
    intro p
    rw [w233471]
    obtain ⟨t, ht⟩ := hgs p.1 (hS.1 p.1.2)
    show tg p.1 * w592866 p.1 * (g p.1 p.2.1 * H p.1 p.2.2 - g p.1 p.2.2 * H p.1 p.2.1) = 0
    rw [ht, ht]; ring
  have hrank : (Set.range R).finrank ℂ ≤ n * r' := by
    have := Submodule.finrank_le (Submodule.span ℂ (Set.range R))
    simpa [Set.finrank] using this
  have w477261 := w249835.w579332 (S × Fin n × Fin n) (Fin n × Fin r') R (B + B) (n * r') (by linarith) w184270 hrank x₀ hx₀
  obtain ⟨v, ⟨w910205, w483633⟩, y₂, hy₂, j₂, w879684⟩ : ∃ v : (Fin n × Fin r') → ℂ, ((∀ p, R p ⬝ᵥ v = 0) ∧
      ∀ q, w134706 (((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ))) (v q)) ∧ ∃ y ∈ D.X, ∃ j, V v y j ≠ 0 := by
    by_contra hc
    push Not at hc
    let Z : Submodule ℂ ((Fin n × Fin r') → ℂ) :=
      { carrier := {x | ∀ y ∈ D.X, ∀ j, V x y j = 0}
        add_mem' := by
          intro a b ha hb y hy j
          have h1 : V a y j = 0 := ha y hy j
          have h2 : V b y j = 0 := hb y hy j
          show ∑ l, (a + b) (j, l) * u y l = 0
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
        zero_mem' := by
          intro y hy j
          show ∑ l, (0 : (Fin n × Fin r') → ℂ) (j, l) * u y l = 0
          simp
        smul_mem' := by
          intro c x hx y hy j
          have h1 : V x y j = 0 := hx y hy j
          show ∑ l, (c • x) (j, l) * u y l = 0
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          rw [show ∑ l, x (j, l) * u y l = 0 from h1, mul_zero] }
    have h0 : x₀ ∈ Z := (Submodule.span_le (p := Z)).2 (fun v w573381 => show v ∈ Z from hc v w573381) w477261
    obtain ⟨y₁, hy₁, _⟩ := hgne
    exact w613953 y₁ hy₁ (funext fun j => h0 y₁ hy₁ j)
  have w478351 : ∀ y ∈ S, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    by_cases hg0 : g y = 0
    · rw [hg0]; simp
    · have h3 := w910205 (⟨y, hy⟩, i, j)
      rw [w233471] at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (mul_ne_zero (w489076 ⟨y, hy⟩ hg0) (w371177 ⟨y, hy⟩))
      · exact h4
  have w176635 : ∀ j, D.w387038 M k (V v · j) := fun j => w862352 hu (fun l => v (j, l))
  have w522222 : ∀ y ∈ D.X, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    have hF : D.w387038 M (k' + k) (fun y => g y i * V v y j - g y j * V v y i) :=
      w985451 (w691882 (w295084 i) (w176635 j)) (w691882 (w295084 j) (w176635 i))
    exact hS.2 (k' + k) (by omega) _ hF (fun y hy => w478351 y hy i j) y hy
  obtain ⟨y₁, hy₁, hg₁⟩ := hgne
  obtain ⟨l₁, hl₁⟩ : ∃ l, g y₁ l ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg₁ (funext hc)
  have hm : ∀ i j, ∀ y ∈ D.X, H y i * V v y j - H y j * V v y i = 0 := by
    intro i j
    let m : w295602 D.n ℝ → ℂ := fun y => H y i * V v y j - H y j * V v y i
    have w917482 : ∀ y ∈ D.X, g y ≠ 0 → m y = 0 := by
      intro y hy hgy
      obtain ⟨t, ht⟩ := hgs y hy
      have w846707 : t ≠ 0 := by
        rintro rfl
        exact hgy (funext fun i => by simp [ht])
      have h5 := w522222 y hy i j
      rw [ht i, ht j] at h5
      have w911673 : t * m y = 0 := by
        show t * (H y i * V v y j - H y j * V v y i) = 0
        linear_combination h5
      exact (mul_eq_zero.1 w911673).resolve_left w846707
    have w575453 : ∀ y ∈ D.X, g y l₁ = (1 + m y) * g y l₁ := by
      intro y hy
      by_cases hgy : g y = 0
      · rw [hgy]; simp
      · rw [w917482 y hy hgy]; ring
    have w701725 : D.w750543 (fun y => 1 + m y) := w106664 D (w843380 D 1)
      (w161498 D (w792931 D (w368621 i).1.1 (w176635 j).1.1) (w792931 D (w368621 j).1.1 (w176635 i).1.1))
    rcases hE.w978679 k' (g · l₁) (g · l₁) (fun y => 1 + m y) (w295084 l₁) (w295084 l₁) w701725 w575453 with h0 | hc
    · exact absurd (h0 y₁ hy₁) hl₁
    · intro y hy
      have e1 : 1 + m y = 1 + m D.y₀ := hc y hy
      have e2 : 1 + m y₁ = 1 + m D.y₀ := hc y₁ hy₁
      have w694113 : m y₁ = 0 := w917482 y₁ hy₁ hg₁
      show m y = 0
      linear_combination e1 - e2 + w694113
  obtain ⟨ψ, hψ, w313463⟩ := w983991 D H (V v) (fun j => (w368621 j).1.1) (fun j => (w176635 j).1.1) w613953
    (fun y hy i j => by linear_combination hm i j y hy)
  have hH₂ : H y₂ j₂ ≠ 0 := fun h0 => w879684 (by rw [w313463 y₂ hy₂ j₂, h0, mul_zero])
  rcases hE.w978679 k (V v · j₂) (H · j₂) ψ (w176635 j₂) (w368621 j₂) hψ (fun y hy => w313463 y hy j₂) with h0 | hc
  · exact absurd (h0 y₂ hy₂) hH₂
  · refine ⟨ψ D.y₀, fun j l => v (j, l), ?_, ?_, ?_⟩
    · intro h0
      apply w879684
      rw [w313463 y₂ hy₂ j₂, hc y₂ hy₂, h0, zero_mul]
    · intro j l
      exact w249835.mono (w483633 (j, l)) (w453214 n₀ D.n (v426578 D) Δ M k n r' B hB0 w547519 (hde.trans w547519) w953645 hr')
    · intro y hy j
      rw [w824370 j y hy, ← hc y hy]
      exact (w313463 y hy j).symm
theorem w430158 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (b : w363655) {n : ℕ} (_ : n ≤ w608293) : ∃ c ≤ w399838.A 5 w608293, w399838.w447439.w236842 (fun h : W.w193504 => h n) c := ⟨_, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, w922071 b n⟩
theorem w769207 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (b : w363655) (p : w926680.w487890) {n : ℕ} (h : n ≤ w608293) : ∃ c ≤ w399838.A 37 w608293, w399838.w447439.w236842 (fun h : W.w111948 => h n) c :=
  w399838.w447439.v687841 (j := 32) (k := 5) (w581521.w632733.w779333.w893222 (w399838.w693945.w641148 w774495) b p (w399838.w693945.v381367 h) (w430158 w774495 b h))
end w581521.w632733
