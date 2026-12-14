module
public import P.M24752
public import P.M30227
public import P.M68071
public import P.M48652
public import P.M61922
public import P.M11466

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

variable (w : w178017) {sc : w816080}

theorem w782082 {q qc v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') {L : w131897 → ZMod q} (hL : w369767 L)
    {c : w131897 → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc) {Rx : w131897 → Fin v'}
    (w593010 : ∀ ω, (Rx ω : ℕ) = (L ω).val / qc) : w369767 (fun ω => (c ω, Rx ω)) := by
  classical
  subst hq
  have w573381 : ∀ x : ZMod (qc * v'), x.val / qc < v' := fun x => Nat.div_lt_of_lt_mul (ZMod.val_lt x)
  let f : ZMod (qc * v') → ZMod qc × Fin v' := fun x => ((x.val : ZMod qc), ⟨x.val / qc, w573381 x⟩)
  have hf : Function.Injective f := by
    intro x y hxy
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have w860464 : x.val % qc = y.val % qc := by
      have := congrArg ZMod.val h1
      rwa [ZMod.val_natCast, ZMod.val_natCast] at this
    apply ZMod.val_injective
    calc x.val = qc * (x.val / qc) + x.val % qc := (Nat.div_add_mod _ _).symm
      _ = qc * (y.val / qc) + y.val % qc := by rw [w860464, h2]
      _ = y.val := Nat.div_add_mod _ _
  have hcard : Fintype.card (ZMod (qc * v')) = Fintype.card (ZMod qc × Fin v') := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin]
  have heq : (fun ω => (c ω, Rx ω)) =
      fun ω => Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩) (L ω) := by
    funext ω
    rw [Equiv.ofBijective_apply]
    refine Prod.ext (ZMod.val_injective qc ?_) (Fin.ext ?_)
    · show (c ω).val = ((L ω).val : ZMod qc).val
      rw [hc ω, ZMod.val_natCast]
    · exact w593010 ω
  rw [heq]
  exact w063112.w523873 hL _

theorem w646748 {q qc Ω u v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') (hqc : qc = Ω * u)
    {L : w131897 → ZMod q} (hL : w369767 L) {c : w131897 → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc)
    {V : w131897 → Fin (u * v')} (hV : ∀ ω, (V ω : ℕ) = (L ω).val / Ω) (m : ℕ) [NeZero m] (hm : m ≤ Ω) :
    ∃ E : w131897 → ZMod m, w369767 E ∧ Indep E V ∧
      w239044 ((m : ℝ) / Ω) (fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod m)) (w136914 L) ∧
      w239044 ((m : ℝ) / Ω) (fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod m)) (w136914 c) := by
  haveI : NeZero Ω := ⟨fun h => NeZero.ne qc (by rw [hqc, h, zero_mul])⟩
  have hq' : q = Ω * (u * v') := by rw [hq, hqc, mul_assoc]
  set X₀ : w131897 → ZMod Ω := fun ω => ((L ω).val : ZMod Ω) with w640087
  have w549839 : ∀ ω, (X₀ ω).val = (L ω).val % Ω := fun ω => by simp only [w640087, ZMod.val_natCast]
  obtain ⟨w835569, -, hind⟩ := w250976.mp (w782082 hq' hL (c := X₀) w549839 (Rx := V) hV)
  obtain ⟨E, Q, w089491, w997125, hpr⟩ := w528022 (q := Ω) (m := m) hm w835569 hind
  have w904687 : w369767 E := (w250976.mp w089491).1
  have w952469 : Indep E V := w997125.mono (fun ω ω' h => (Prod.mk.inj h).1) (fun _ _ h => h)
  have key : ∀ ω, w136914 X₀ ω = w136914 E ω + m * (Q ω : ℕ) → E ω = (((L ω).val % Ω : ℕ) : ZMod m) := by
    intro ω h
    have h' : (((L ω).val % Ω : ℕ) : ℤ) = ((E ω).val : ℤ) + m * (Q ω : ℕ) := by
      rw [← w549839 ω]
      exact h
    have h'' := congrArg (fun z : ℤ => (z : ZMod m)) h'
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val] at h''
    exact h''.symm
  refine ⟨E, w904687, w952469, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (Indep.w381272 w904687 w952469 fun v => Equiv.addRight (((Ω * (v : ℕ) : ℕ) : ZMod m))).1
  · refine le_trans (w612694 (B := fun ω => w136914 X₀ ω ≠ w136914 E ω + m * (Q ω : ℕ)) fun ω w713276 heq => w713276 ?_) hpr
    simp only [w398963, w136914, Int.cast_natCast]
    rw [key ω heq, ← Nat.cast_add, hV ω, Nat.mod_add_div]
  · exact (Indep.w381272 w904687 w952469 fun v => Equiv.addRight (((Ω * ((v : ℕ) % u) : ℕ) : ZMod m))).1
  · refine le_trans (w612694 (B := fun ω => w136914 X₀ ω ≠ w136914 E ω + m * (Q ω : ℕ)) fun ω w713276 heq => w713276 ?_) hpr
    simp only [w398963, w136914, Int.cast_natCast]
    rw [key ω heq, hc ω, hqc, Nat.mod_mul, Nat.cast_add, hV ω]

theorem w178017.w514595.w061711 {q qc Ω u v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') (hqc : qc = Ω * u)
    (hn : sc.n = 1) {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q a) (w121925 : w.w514595 sc qc a) {L : w131897 → ZMod q} (hL : w369767 L)
    {c : w131897 → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc) (w976298 : 10 * sc.Y ≤ sc.τ * Ω) {r : ℝ≥0} (hr : 1 ≤ r) :
    dist (w121925.Y c ⊞₂ r • w851296 w.A.tow058570 fun ω => (L ω).val / Ω)
      (J.Y L ⊞₂ r • w851296 w.A.tow058570 fun ω => (L ω).val / Ω) ≤ 50 * sc.e := by
  classical
  have w879478 := sc.w487912
  have w743664 := sc.w935568
  have he0 := sc.w126749
  have w251178 := sc.w174030
  have w551961 := sc.w282656
  have w239805 := sc.w840497
  have hΛ := sc.w659948
  have w404670 : 0 < sc.T := by linarith
  have w369559 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ w404670] at w251178
  have he1 : sc.e ≤ 1 / 100 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
    nlinarith
  have w417284 : 1 ≤ sc.G := by linarith
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one w404670]; linarith
    exact w239805.trans (pow_le_one₀ (div_nonneg he0.le w404670.le) h1)
  set X := sc.G / sc.e with w836095
  have w878273 : 1 / sc.e ≤ X := div_le_div_of_nonneg_right w417284 he0.le
  have hGX : sc.G ≤ X := by rw [w836095, le_div_iff₀ he0]; nlinarith
  have w706548 : sc.T ≤ 1 / sc.e := by rw [le_div_iff₀ he0]; linarith
  have w329726 : sc.T * sc.T ≤ X := by
    calc sc.T * sc.T ≤ sc.G * (1 / sc.e) := mul_le_mul w743664 w706548 w404670.le (by linarith)
      _ = X := by rw [w836095]; ring
  have w284504 : 10 ^ 4 ≤ X := by nlinarith
  have hX1 : 1 ≤ X := by linarith
  have w018205 : sc.T ≤ X := w743664.trans hGX
  have w403771 : 10 * sc.T / sc.e ≤ 10 * X ^ 2 := by
    rw [div_eq_mul_one_div, mul_assoc]
    have : sc.T * (1 / sc.e) ≤ X * X := mul_le_mul w018205 w878273 (by positivity) (by linarith)
    calc 10 * (sc.T * (1 / sc.e)) ≤ 10 * (X * X) := by linarith
      _ = 10 * X ^ 2 := by ring
  have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
  have w477127 : X ≤ X ^ 2 := by
    calc X = X * 1 := by ring
      _ ≤ X * X := by gcongr
      _ = X ^ 2 := by ring
  have hq' : q = Ω * (u * v') := by rw [hq, hqc, mul_assoc]
  haveI : NeZero Ω := ⟨fun h => NeZero.ne qc (by rw [hqc, h, zero_mul])⟩
  have w342086 : ∀ ω, (L ω).val / Ω < u * v' := fun ω =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt (L ω)) hq')
  set V : w131897 → Fin (u * v') := fun ω => ⟨(L ω).val / Ω, w342086 ω⟩ with w885043
  have hV : ∀ ω, (V ω : ℕ) = (L ω).val / Ω := fun ω => rfl
  have w455506 : Loc V := by
    obtain ⟨I, hI⟩ := hL.1
    refine ⟨I, ?_⟩
    intro x y h
    exact Fin.ext (show (L x).val / Ω = (L y).val / Ω by rw [hI h])
  have w406998 : w369767 V := by
    have w549839 : ∀ ω, (((L ω).val : ZMod Ω)).val = (L ω).val % Ω := fun ω => ZMod.val_natCast _ _
    exact (w250976.mp (w782082 hq' hL (c := fun ω => ((L ω).val : ZMod Ω)) w549839 (Rx := V) hV)).2.1
  have huv : 0 < u * v' := Nat.pos_of_ne_zero fun h => NeZero.ne q (by rw [hq', h, mul_zero])
  have w225238 : (1 : ℝ) ≤ Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Ω)
  have w760078 : H V ≤ sc.T := by
    rw [w369767.H w406998, Fintype.card_fin]
    calc Real.log ((u * v' : ℕ) : ℝ) ≤ Real.log q := by
          apply Real.log_le_log (by exact_mod_cast huv)
          rw [hq']
          push_cast
          exact le_mul_of_one_le_left (by positivity) w225238
      _ ≤ sc.T := J.w221366
  have w763129 : ∀ ω, (L ω).val / qc < v' := fun ω =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt (L ω)) hq)
  have hcu : w369767 c :=
    (w250976.mp (w782082 hq hL hc (Rx := fun ω => ⟨(L ω).val / qc, w763129 ω⟩) fun _ => rfl)).1
  have w737560 : w851296 w.A.tow058570 (fun ω => (L ω).val / Ω) = w851296 w.A.tow058570 V :=
    w715882 (fun ω ω' h => by rw [← hV ω, ← hV ω', h]) (fun ω ω' h => Fin.ext h)
  rw [w737560]
  set F := w851296 w.A.tow058570 V with w517647
  refine le_trans (w627611 F (w121925.Y c) (J.Y L) hr) ?_
  show dist (w121925.Y c ⊞₂ (1 : ℝ≥0) • F) (J.Y L ⊞₂ (1 : ℝ≥0) • F) ≤ 50 * sc.e
  rw [one_smul]
  have hN1 : 1 ≤ √sc.T := Real.one_le_sqrt.mpr (by linarith)
  have hF := w443747 w w455506 hN1 he0 (by linarith) (by rw [Real.sq_sqrt w404670.le]; exact w760078)
  rw [Real.sq_sqrt w404670.le] at hF
  have hF0 : F.v463997 = 0 := (w.A.tow058570.w292090 (w437213 w455506)).1
  set δ := sc.e / 10 with w930953
  have w522544 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by linarith
  have w043364 : (1 : ℝ) ≤ 10 * sc.T / sc.e := by rw [le_div_iff₀ he0]; linarith
  obtain ⟨A', w440025, w361005⟩ := w121925.approx c hcu
  obtain ⟨B', w387264, w071848⟩ := J.approx L hL
  obtain ⟨v₁, hv₁, w177283, -⟩ := w848870 w w440025 hF0 hF w522544 hδ1 w417284 w043364 rfl rfl
  obtain ⟨v₂, hv₂, w150778, -⟩ := w848870 w w387264 hF0 hF w522544 hδ1 w417284 w043364 rfl rfl
  have hx₁ : w.v090508 (w121925.Y c ⊞₂ F) (2 * (sc.G + 10 * sc.T / sc.e + 4))
      (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 4) *
        Real.log (2 * (sc.G + 10 * sc.T / sc.e + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨v₁, hv₁, ?_⟩
    calc dist v₁ (w121925.Y c ⊞₂ F) ≤ dist v₁ (A' ⊞₂ F) + dist (A' ⊞₂ F) (w121925.Y c ⊞₂ F) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist A' (w121925.Y c) + dist F F) := add_le_add w177283 (w933315 _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hx₂ : w.v090508 (J.Y L ⊞₂ F) (2 * (sc.G + 10 * sc.T / sc.e + 4))
      (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 4) *
        Real.log (2 * (sc.G + 10 * sc.T / sc.e + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨v₂, hv₂, ?_⟩
    calc dist v₂ (J.Y L ⊞₂ F) ≤ dist v₂ (B' ⊞₂ F) + dist (B' ⊞₂ F) (J.Y L ⊞₂ F) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist B' (J.Y L) + dist F F) := add_le_add w150778 (w933315 _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  set S := 20 * X ^ 2 with w677583
  have hS0 : 0 < S := by positivity
  set K := sc.e ^ 2 / (800 * S) with w423438
  have hK0 : 0 < K := by positivity
  have hSK : √(8 * S * K) = sc.e / 10 := by
    rw [w423438, show 8 * S * (sc.e ^ 2 / (800 * S)) = (sc.e / 10) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have hSA : sc.G + 2 * δ ≤ S := by linarith
  have w045178 : 10 * sc.T / sc.e + 2 * δ ≤ S := by linarith
  have w064955 : sc.ω.w953472 sc.e _ := w121925.names c hcu
  have M2 : sc.ω.w953472 sc.e _ := J.names L hL
  have w654583 := w.w950564 (w121925.approx c hcu) hF w522544 hSA w045178 hK0 sc.ω
  have w882884 := w.w950564 (J.approx L hL) hF w522544 hSA w045178 hK0 sc.ω
  have hfin := v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω w064955 M2) w654583) w882884
  replace hfin : sc.ω.w953472 (sc.e + sc.e + (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) +
      (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ)) fun P => dist (w.A.w420401 P (w121925.Y c ⊞₂ F)) (w.A.w420401 P (J.Y L ⊞₂ F)) ≤
      10 * sc.e + 16 * δ + 2 * (sc.e / 10) := by
    refine hfin.mono sc.ω le_rfl fun P w572634 hP => ?_
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hP
    have w768970 := (sc.w694196 P w572634).2
    haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have w780938 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) = P := by rw [hn, pow_one]
    have w286259 : (0 : ℝ) < Ω := by linarith
    have w146161 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Ω ≤ sc.τ := by
      rw [div_le_iff₀ w286259, w780938]
      have : (0 : ℝ) ≤ P := by positivity
      linarith
    have w460360 : (P : ℕ) ^ sc.n ≤ Ω := by
      have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ Ω := by
        rw [w780938]
        have : (0 : ℝ) ≤ P := by positivity
        have : sc.τ * Ω ≤ Ω := mul_le_of_le_one_left w286259.le hτ1
        linarith
      exact_mod_cast this
    obtain ⟨E, w904687, w952469, w017120, w270960⟩ := w646748 hq hqc hL hc hV ((P : ℕ) ^ sc.n) w460360
    have d1 := h1 _ ⟨w270960.1, w270960.2.trans w146161⟩
    have d2 := h2 _ ⟨w017120.1, w017120.2.trans w146161⟩
    have w196547 : w.A.w420401 P F = w851296 (w.A.res P) V := w405871 P w455506
    have w789555 := (w.w487881 w121925.w321324 w121925.le_one P w455506 w904687 w952469
        fun v => ((Ω * ((v : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))).trans
      (w.w487881 J.w321324 J.le_one P w455506 w904687 w952469
        fun v => ((Ω * (v : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))).symm
    have t1 := (w933315 (w.A.w420401 P (w121925.Y c)) (w851296 (w.A.res P) V)
      (w.v439092 P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
      (w851296 (w.A.res P) V))
    have w823203 := (w933315 (w.v439092 P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
      (w851296 (w.A.res P) V) (w.A.w420401 P (J.Y L)) (w851296 (w.A.res P) V))
    rw [dist_self] at t1 w823203
    rw [dist_comm] at d2
    have tr := dist_triangle4 (w.A.w420401 P (w121925.Y c) ⊞₂ w851296 (w.A.res P) V)
      ((w.v439092 P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ w851296 (w.A.res P) V)
      ((w.v439092 P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ w851296 (w.A.res P) V)
      (w.A.w420401 P (J.Y L) ⊞₂ w851296 (w.A.res P) V)
    have t2 : dist ((w.v439092 P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        w851296 (w.A.res P) V) ((w.v439092 P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        w851296 (w.A.res P) V) = 0 := by rw [w789555, dist_self]
    have hmid : dist (w.A.w420401 P (w121925.Y c) ⊞₂ w.A.w420401 P F) (w.A.w420401 P (J.Y L) ⊞₂ w.A.w420401 P F) ≤
        2 * sc.e := by
      rw [w196547]
      linarith
    rw [hSK] at h3 h4
    rw [dist_comm] at h4
    have := dist_triangle4 (w.A.w420401 P (w121925.Y c ⊞₂ F)) (w.A.w420401 P (w121925.Y c) ⊞₂ w.A.w420401 P F)
      (w.A.w420401 P (J.Y L) ⊞₂ w.A.w420401 P F) (w.A.w420401 P (J.Y L ⊞₂ F))
    linarith
  have hsq : √sc.T ≤ sc.T := by
    calc √sc.T = √sc.T * 1 := by ring
      _ ≤ √sc.T * √sc.T := by gcongr
      _ = sc.T := Real.mul_self_sqrt w404670.le
  have w977415 : √sc.T + 1 ≤ 2 * X := by linarith
  have h5 : X ≤ X ^ 5 := le_self_pow₀ hX1 (by norm_num)
  have w897816 : 1 / sc.e ^ 2 ≤ X ^ 2 := by
    rw [one_div, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) w878273 2
  have w749463 : 2 * S / δ ≤ 400 * X ^ 3 := by
    rw [w930953, div_div_eq_mul_div, show 2 * S * 10 / sc.e = 20 * S * (1 / sc.e) by ring]
    calc 20 * S * (1 / sc.e) ≤ 20 * S * X := by gcongr
      _ = 400 * X ^ 3 := by rw [w677583]; ring
  have w773225 : sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ) ≤ 2 * 10 ^ 7 * X ^ 5 := by
    have : 2000 * S * (2 * S / δ) ≤ 16 * 10 ^ 6 * X ^ 5 := by
      calc 2000 * S * (2 * S / δ) ≤ 2000 * (20 * X ^ 2) * (400 * X ^ 3) := by rw [w677583]; gcongr
        _ = 16 * 10 ^ 6 * X ^ 5 := by ring
    linarith
  have w208376 : (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) ≤ 1 / 10 := by
    rw [← div_div]
    refine w997887 w284504 ?_ hΛ
    rw [w423438, div_div_eq_mul_div]
    calc _ ≤ 2 * 10 ^ 7 * X ^ 5 * (800 * S) / sc.e ^ 2 := by gcongr
      _ = 2 * 10 ^ 7 * X ^ 5 * (800 * S) * (1 / sc.e ^ 2) := by ring
      _ ≤ 2 * 10 ^ 7 * X ^ 5 * (800 * S) * X ^ 2 := by gcongr
      _ = 32 * 10 ^ 10 * X ^ 9 := by rw [w677583]; ring
      _ ≤ 10 ^ 13 * X ^ 9 := by gcongr; norm_num
  set S₁ := sc.G + 10 * sc.T / sc.e + 4 with hS₁
  have w331329 : S₁ ≤ 15 * X ^ 2 := by linarith
  have w107420 : 4 ≤ S₁ := by
    have : 0 ≤ 10 * sc.T / sc.e := by positivity
    linarith
  set S' := 40 * X ^ 2 with w177208
  have w702513 : 0 < S' := by positivity
  set K' := sc.e ^ 2 / (800 * S') with w831577
  have w382530 : 0 < K' := by positivity
  have w447733 : √(8 * S' * K') = sc.e / 10 := by
    rw [w831577, show 8 * S' * (sc.e ^ 2 / (800 * S')) = (sc.e / 10) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have w672147 : 2 * S₁ + 2 * δ ≤ S' := by linarith
  have w502370 : 1 ≤ 2 * S₁ / δ := by rw [le_div_iff₀ w522544]; linarith
  have w463900 : Real.log (2 * S₁ / δ) ≤ 2 * S₁ / δ :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w823810 : 0 ≤ Real.log (2 * S₁ / δ) := Real.log_nonneg w502370
  have w735630 : 2 * S₁ / δ ≤ 300 * X ^ 3 := by
    rw [w930953, div_div_eq_mul_div, show 2 * S₁ * 10 / sc.e = 20 * S₁ * (1 / sc.e) by ring]
    calc 20 * S₁ * (1 / sc.e) ≤ 20 * (15 * X ^ 2) * X := by gcongr
      _ = 300 * X ^ 3 := by ring
  have hB₁ : sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) ≤ 10 ^ 7 * X ^ 5 := by
    have : 2000 * S₁ * Real.log (2 * S₁ / δ) ≤ 2000 * (15 * X ^ 2) * (300 * X ^ 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left w331329 (by norm_num)) (w463900.trans w735630) w823810 (by positivity)
    have w004267 : 2000 * (15 * X ^ 2) * (300 * X ^ 3) = 9 * 10 ^ 6 * X ^ 5 := by ring
    linarith
  have w158757 : 2 * S' / δ ≤ 800 * X ^ 3 := by
    rw [w930953, div_div_eq_mul_div, show 2 * S' * 10 / sc.e = 20 * S' * (1 / sc.e) by ring]
    calc 20 * S' * (1 / sc.e) ≤ 20 * S' * X := by gcongr
      _ = 800 * X ^ 3 := by rw [w177208]; ring
  have w992630 : (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) +
      (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ)) + 2000 * S' * (2 * S' / δ)) /
      (K' * sc.ω.Λ) ≤ 1 / 10 := by
    rw [← div_div]
    refine w997887 w284504 ?_ hΛ
    have hnum : sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) +
        (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ)) + 2000 * S' * (2 * S' / δ) ≤
        10 ^ 8 * X ^ 5 := by
      have : 2000 * S' * (2 * S' / δ) ≤ 64 * 10 ^ 6 * X ^ 5 := by
        calc 2000 * S' * (2 * S' / δ) ≤ 2000 * (40 * X ^ 2) * (800 * X ^ 3) := by rw [w177208]; gcongr
          _ = 64 * 10 ^ 6 * X ^ 5 := by ring
      linarith
    rw [w831577, div_div_eq_mul_div]
    calc _ ≤ 10 ^ 8 * X ^ 5 * (800 * S') / sc.e ^ 2 := by gcongr
      _ = 10 ^ 8 * X ^ 5 * (800 * S') * (1 / sc.e ^ 2) := by ring
      _ ≤ 10 ^ 8 * X ^ 5 * (800 * S') * X ^ 2 := by gcongr
      _ = 32 * 10 ^ 11 * X ^ 9 := by rw [w177208]; ring
      _ ≤ 10 ^ 13 * X ^ 9 := by gcongr; norm_num
  have hdist := w.w761885 hx₁ hx₂ w522544 w672147 w672147 w382530 sc.ω hfin (by linarith)
  rw [w447733] at hdist
  linarith

end w883580
