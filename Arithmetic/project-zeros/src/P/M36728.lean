module

public import P.M03889
public import P.M16123

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w765066

variable {I I' : Finset w656522} {x x' : w142571 w656522} {j m n : ℕ} {E : Finset ℝ} {R δ : ℝ}

def w473819 (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))) (c : Fin m)
    (ω : w731238 (I ∪ I') j) : w731238 I j × w731238 I' j :=
  ((g c).1 • ω.v163401 subset_union_left, (g c).2 • ω.v163401 subset_union_right)

variable {g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))}

theorem w119099 (c : Fin m) :
    Function.Injective (w473819 g c : w731238 (I ∪ I') j → _) := by
  intro ω ω' h
  simp only [w473819, Prod.mk.injEq, smul_left_cancel_iff] at h
  exact w731238.w803393 subset_union_left subset_union_right subset_rfl (Prod.ext h.1 h.2)

private theorem w730559 (σ : Equiv.Perm (Fin (2 ^ j))) (Y : v973332 w656522) (ω ω' : w731238 I j) :
    (σ • ω).w501155 Y = (σ • ω').w501155 Y ↔ ω.w501155 Y = ω'.w501155 Y := by
  rw [w731238.w817483, w731238.w817483]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (σ i), fun h => h ▸ rfl⟩

theorem w949364 (hx : w338030 I x) (hx' : w338030 I' x') {e : ℝ} (he : 0 < e) (c : Fin m)
    (ω ω' : w731238 (I ∪ I') j) : ω.w501155 (x.add x' e) = ω'.w501155 (x.add x' e) ↔
      (w473819 g c ω).1.w501155 (x e) = (w473819 g c ω').1.w501155 (x e) ∧
      (w473819 g c ω).2.w501155 (x' e) = (w473819 g c ω').2.w501155 (x' e) := by
  rw [w120051 he,
    w731238.w492758 subset_union_left subset_union_right (hx.2.pos e he) (hx'.2.pos e he)]
  simp only [w473819, w730559]

def w502884 (E : Finset ℝ) (j : ℕ) (e : E) : v297605 := !₂[e * v489123 j, 0]

structure w077896 (I I' : Finset w656522) (E : Finset ℝ) (x x' : w142571 w656522) : Prop where
  on : w338030 I x
  w937026 : w338030 I' x'
  sub : w162415 x ⊆ E
  sub' : w162415 x' ⊆ E
  sub_add : w162415 (x.add x') ⊆ E

private theorem w967309 (hx : x.v818032) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    w623087 (R * v489123 j) (w936871 I j x E) (w928243 I j x) :=
  w479292 hx (w034672 hx) (fun e he => (hE e he).1) fun e he =>
    mul_le_mul_of_nonneg_right (hE e he).2 (w529570 j).le

private theorem w405360 (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    (w936871 I j x E).w570589 ≤ R * v489123 j :=
  w981618 hR fun e he => (abs_of_pos (hE e he).1).le.trans (hE e he).2

private theorem w311464 (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    ((w936871 I j x E).mul (w936871 I' j x' E)).w570589 ≤ R * v489123 j := by
  rw [v879065.w540595]
  exact max_le (w405360 hR hE) (w405360 hR hE)

private theorem w100355 (h : w077896 I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : (w731238 I j × w731238 I' j) × Fin n → w731238 (I ∪ I') j × Fin m} (hφ : Function.Injective φ)
    (hg : ∀ β, w473819 g (φ β).2 (φ β).1 = β.1)
    (hδ : |w514920 (x.add x') (I ∪ I') j - (w514920 x I j + w514920 x' I' j)| ≤ δ) (c : ℝ) :
    w312659 φ (Fin m) (w502884 E j) δ (R * v489123 j) (((w928243 I j x).mul (w928243 I' j x')).up c)
      ((w928243 (I ∪ I') j (x.add x')).up c) := by
  refine ⟨_, _, (v879065.w671985.mul (w617222 h.sub) (w617222 h.sub')).up le_rfl,
    w896307 hφ (fun β => (φ β).2) _ (((w451212 ..).mul (w451212 ..)).up c)
      ((w451212 ..).up c) (fun _ _ h => h none rfl) ?_ ?_,
    (w967309 ⟨_, (w338030.add h.on h.w937026).2⟩ hE).up c, w311464 hR hE,
    w405360 (I := I ∪ I') (x := x.add x') hR hE⟩
  · rintro ((_ | e) | (_ | e)) <;> first
      | refine .inr ⟨⟨e, rfl⟩, fun β β' hc hl => ?_⟩
      | exact .inl rfl
    all_goals
      have := (w949364 (g := g) h.on h.w937026 (hE e e.2).1 (φ β).2 _ _).1 (hl (some e) rfl)
      rw [hg, hc, hg] at this
      first | exact this.1 | exact this.2
  · simp only [v879065.up, v879065.mul, w936871]; linarith [(abs_le.1 hδ).2]

private theorem w215224 (h : w077896 I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : w731238 (I ∪ I') j × Fin m → (w731238 I j × w731238 I' j) × Fin n} (hφ : Function.Injective φ)
    (hg : ∀ β, (φ β).1 = w473819 g β.2 β.1)
    (hδ : |w514920 (x.add x') (I ∪ I') j - (w514920 x I j + w514920 x' I' j)| ≤ δ) (c : ℝ) :
    w312659 φ (Fin m) (w502884 E j) δ (R * v489123 j) ((w928243 (I ∪ I') j (x.add x')).up c)
      (((w928243 I j x).mul (w928243 I' j x')).up c) := by
  refine ⟨_, _, (w617222 h.sub_add).up le_rfl,
    w896307 hφ (fun β => β.2) _ ((w451212 ..).up c)
      (((w451212 ..).mul (w451212 ..)).up c)
      (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) ?_ ?_,
    ((w967309 ⟨_, h.on.2⟩ hE).mul (w967309 ⟨_, h.w937026.2⟩ hE)).up c,
    w405360 (I := I ∪ I') (x := x.add x') hR hE, w311464 hR hE⟩
  · rintro (_ | e)
    · exact .inl rfl
    · refine .inr ⟨⟨e, rfl⟩, fun β β' hc hl => ?_⟩
      have h1 : (φ β).1.1.w501155 (x e) = (φ β').1.1.w501155 (x e) := hl (.inl (some e)) rfl
      have h2 : (φ β).1.2.w501155 (x' e) = (φ β').1.2.w501155 (x' e) := hl (.inr (some e)) rfl
      rw [hg, hg, ← hc] at h1 h2
      exact (w949364 (g := g) h.on h.w937026 (hE e e.2).1 β.2 _ _).2 ⟨h1, h2⟩
  · simp only [v879065.up, v879065.mul, w936871]; linarith [(abs_le.1 hδ).1]

private theorem w577571 (hd : Disjoint I I') {ι : Type} [Fintype ι]
    (z : ι → w142571 w656522 × w142571 w656522) (hz : ∀ i, w338030 I (z i).1 ∧ w338030 I' (z i).2) :
    ∃ (E : Finset ℝ) (R C : ℝ), 0 ≤ R ∧ (∀ e ∈ E, e ∈ Set.Ioc 0 R) ∧
      ∀ i, w077896 I I' E (z i).1 (z i).2 ∧ ∀ j, #(I ∪ I') ≤ j →
        |w514920 ((z i).1.add (z i).2) (I ∪ I') j - (w514920 (z i).1 I j + w514920 (z i).2 I' j)| ≤
          C * (v489123 j * (j + 1)) := by
  classical
  choose C hC using fun i => w569753 hd (hz i).1 (hz i).2
  let B i := w162415 (z i).1 ∪ w162415 (z i).2 ∪ w162415 ((z i).1.add (z i).2)
  have hmem i : B i ⊆ univ.biUnion B := subset_biUnion_of_mem B (mem_univ i)
  refine ⟨univ.biUnion B, ∑ e ∈ univ.biUnion B, |e|, ∑ i, |C i|, sum_nonneg fun _ _ => abs_nonneg _,
    fun e he => ⟨?_, (le_abs_self e).trans (single_le_sum (fun e _ => abs_nonneg e) he)⟩,
    fun i => ⟨⟨(hz i).1, (hz i).2, fun e he => hmem i (by simp [B, he]),
      fun e he => hmem i (by simp [B, he]), fun e he => hmem i (by simp [B, he])⟩,
    fun j hj => (hC i j hj).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (fun i _ => abs_nonneg (C i)) (mem_univ i)))
      (mul_nonneg (w529570 j).le (by positivity)))⟩⟩
  obtain ⟨i, -, he⟩ := mem_biUnion.1 he
  simp only [B, mem_union] at he
  rcases he with (he | he) | he <;> exact w007551 he

private theorem w607482 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ c * b) :
    Real.log a - Real.log b ≤ Real.log c := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_log (div_pos ha hb) ((div_le_iff₀ hb).2 h)

private theorem w789698 {m C j : ℕ} (hm : 0 < m) (h : m ≤ (2 ^ j) ^ C) :
    Real.log m ≤ C * (j + 1) := by
  have h2 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 1)
    (Nat.cast_nonneg (α := ℝ) j)
  calc Real.log m ≤ Real.log (((2 : ℝ) ^ j) ^ C) :=
        Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)
    _ = C * (j * Real.log 2) := by rw [Real.log_pow, Real.log_pow]
    _ ≤ C * (j + 1) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg C)

private theorem w662859 {η : ℝ} (hη : 1 < η) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1))
    (C R C' L : ℝ) :
    ∀ᶠ j : ℕ in atTop, Real.exp (Real.log (f j) + 2 * (C * (v489123 j * (j + 1))) +
      2 * Real.pi * (R * v489123 j) * (C' * (j + 1)) + 14 * (R * v489123 j) * L) ≤ η := by
  have hw := w863367
  have h0 : Tendsto (fun j : ℕ => Real.exp (Real.log (f j) + 2 * (C * (v489123 j * (j + 1))) +
      2 * Real.pi * R * C' * (v489123 j * (j + 1)) + 14 * R * L * v489123 j)) atTop
      (𝓝 (Real.exp (Real.log 1 + 2 * (C * 0) + 2 * Real.pi * R * C' * 0 + 14 * R * L * 0))) :=
    (Real.continuous_exp.tendsto _).comp
      (((((Real.continuousAt_log one_ne_zero).tendsto.comp hf).add
        ((hw.const_mul C).const_mul 2)).add (hw.const_mul _)).add (w919663.const_mul _))
  simp only [Real.log_one, mul_zero, add_zero, Real.exp_zero] at h0
  filter_upwards [h0.eventually (ge_mem_nhds hη)] with j hj
  convert hj using 2; ring

theorem w111686 (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (w142571 w656522 × w142571 w656522)) (a : ι → Tag (w142571 w656522 × w142571 w656522)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, w338030 I (b k).c.1 ∧ w338030 I' (b k).c.2) (ha : ∀ i, w338030 I (a i).c.1 ∧ w338030 I' (a i).c.2)
    {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (w482381 1 (fun k => (w928243 (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (w928243 (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (w482381 1 (fun k => ((w928243 I j (b k).c.1).mul (w928243 I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((w928243 I j (a i).c.1).mul (w928243 I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := by
  classical
  obtain ⟨E, R, C, hR, hE, hF⟩ :=
    w577571 hd (Sum.elim (fun k => (b k).c) fun i => (a i).c) (Sum.rec hb ha)
  obtain ⟨C₂, hC₂⟩ := w620536 subset_union_left subset_union_right hd subset_rfl
  have hlim : Tendsto (fun j : ℕ => (1 : ℝ) / 2 ^ j) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hhi : Tendsto (fun j : ℕ => 1 + (1 : ℝ) / 2 ^ j) atTop (𝓝 1) := by
    simpa using hlim.const_add 1
  have hlo : Tendsto (fun j : ℕ => (1 - (1 : ℝ) / 2 ^ j)⁻¹) atTop (𝓝 1) := by
    simpa using (hlim.const_sub 1).inv₀ (by norm_num)
  let L := Real.log (Fintype.card ι) + Real.log (Fintype.card κ)
  filter_upwards [w662859 hη hhi C R C₂ L, w662859 hη hlo C R C₂ L,
    eventually_ge_atTop (#(I ∪ I') + 1)] with j w937123 hjl hj
  intro P Q
  obtain ⟨m', lo, hi, g, w971163, hm, w005232, hch, hS⟩ := hC₂ j hj
  have w187398 : #(I ∪ I') ≤ j := by omega
  have := w731238.v221347 ((card_le_card (subset_union_left (s₂ := I'))).trans w187398)
  have := w731238.v221347 ((card_le_card (subset_union_right (s₁ := I))).trans w187398)
  have := w731238.v221347 w187398
  let S : w731238 I j × w731238 I' j → Finset (Fin m') := fun y => {c | ∃ ω, w473819 g c ω = y}
  have w898539 : ∀ y c, c ∈ S y ↔ ∃ ω, w473819 g c ω = y := by simp [S]
  have hSc : ∀ y, #(S y) ∈ Set.Icc lo hi := fun y => hS y.1 y.2
  obtain ⟨y⟩ : Nonempty (w731238 I j × w731238 I' j) := inferInstance
  have hm0 : 0 < m' := w971163.trans_le ((hSc y).1.trans ((card_le_univ _).trans (by simp)))
  have : Nonempty (Fin m') := ⟨⟨0, hm0⟩⟩
  have hR' : 0 ≤ R * v489123 j := mul_nonneg hR (w529570 j).le
  have hq : ∀ p, ‖w502884 E j p‖ ≤ R * v489123 j := fun p => by
    rw [w502884, w382070, abs_mul, abs_of_pos (hE p p.2).1, abs_of_pos (w529570 j)]
    exact mul_le_mul_of_nonneg_right (hE p p.2).2 (w529570 j).le
  have hμ : Real.log (Fintype.card (Fin m')) ≤ C₂ * (j + 1) := by
    rw [Fintype.card_fin]; exact w789698 hm0 hm
  have hcard : ∀ (A : Type) [Fintype A] [Nonempty A], (0 : ℝ) < Fintype.card A :=
    fun _ _ _ => Nat.cast_pos.2 Fintype.card_pos
  constructor
  · obtain ⟨φ, hφ, hg⟩ := w107249 (w473819 g) w119099 S w898539 fun y => (hSc y).2
    have : Nonempty (Fin hi) := ⟨⟨0, w971163.trans_le ((hSc y).1.trans (hSc y).2)⟩⟩
    refine (w981068 F hφ hR' hq
      (fun k => w215224 (hF (.inl k)).1 hR hE hφ hg ((hF (.inl k)).2 j w187398) (-(b k).h))
      (fun i => w215224 (hF (.inr i)).1 hR hE hφ hg ((hF (.inr i)).2 j w187398) (a i).h) m
      (w607482 (mul_pos (hcard _) (hcard _)) (mul_pos (hcard _) (hcard _)) ?_) hμ).trans
      (mul_le_mul_of_nonneg_right w937123 (w930260.w068577 _ _ _))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast
    ring_nf at hch ⊢; linarith
  · obtain ⟨φ, hφ, hg⟩ := w958912 (w473819 g) S w898539 fun y => (hSc y).1
    have : Nonempty (Fin lo) := ⟨⟨0, w971163⟩⟩
    have h2 : (1 : ℝ) / 2 ^ j < 1 := by
      rw [div_lt_one (by positivity)]; exact one_lt_pow₀ one_lt_two (by omega)
    refine (w981068 F hφ hR' hq
      (fun k => w100355 (hF (.inl k)).1 hR hE hφ hg ((hF (.inl k)).2 j w187398) (-(b k).h))
      (fun i => w100355 (hF (.inr i)).1 hR hE hφ hg ((hF (.inr i)).2 j w187398) (a i).h) m
      (w607482 (mul_pos (hcard _) (hcard _)) (mul_pos (hcard _) (hcard _))
        ((le_inv_mul_iff₀ (by linarith)).2 ?_)) hμ).trans
      (mul_le_mul_of_nonneg_right hjl (w930260.w068577 _ _ _))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast
    ring_nf at w005232 ⊢; linarith

end w357961.v174784.w765066
