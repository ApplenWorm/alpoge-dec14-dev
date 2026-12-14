module

public import P.M73537

namespace w357961.w534253.w357961.w080701.w860538
export _root_.w357961.w080701.w860538 (w250846)
end w357961.w534253.w357961.w080701.w860538
namespace w357961.w534253.w357961.w080701.w855494
export _root_.w357961.w080701.w855494 (w559904 Tag w736978 w423369 w689043 w296495)
export _root_.w357961.w080701.w855494 (w421896 w486073)
end w357961.w534253.w357961.w080701.w855494
namespace w357961.w534253.w357961.w080701.w855494.Tag
export _root_.w357961.w080701.w855494.Tag (move)
end w357961.w534253.w357961.w080701.w855494.Tag
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w049190 w689043 w855575)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w855494
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.w855494

open w903466 v767560 w322504 Submodule

section w113612

variable {K : Type} [Field K] {N : w322504.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w152161 (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K) (x y : ι → N.F)
    (α : ι → ℝ) : w486073 t (fun i => if c i then x i else y i) α =
      w486073 (fun k i => if c i then t k i else 0) x α ⊔
        w486073 (fun k i => if c i then 0 else t k i) y α := by
  simp only [w486073, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  split_ifs <;> simp only [v747052.Sub.v345744] <;>
    rw [show Matrix.of (fun _ _ => (0 : K)) = (0 : Matrix κ Unit K) by ext; rfl,
      v747052.Sub.w679744] <;> simp

theorem w969651 (ψ : N.tov747052.Hom N.tov747052)
    (hψ : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), w553964 (M := N) (ψ.app ι S) = w553964 S) {a b : N.F}
    (o : w560912.w880964 a b) (ha : w842033 ψ (hψ Unit) a = a) {x y x' y' : ι → N.F}
    (hx : ∀ i, w842033 ψ (hψ Unit) (x i) = x' i) (hy : ∀ i, w842033 ψ (hψ Unit) (y i) = y' i)
    (k : ∀ i, w560912.w746031 a b (x i) ∧ w560912.w746031 a b (y i))
    (k' : ∀ i, w560912.w746031 a b (x' i) ∧ w560912.w746031 a b (y' i)) (c : ι → Prop) [DecidablePred c]
    (t : Matrix κ ι K) (α : ι → ℝ) : w553964 (w486073 t (fun i => if c i then x' i else y' i ⊞₂ b) α) =
      w553964 (w486073 t (fun i => if c i then x i else y i ⊞₂ b) α) := by
  have o' : w560912.w880964 a (w842033 ψ (hψ Unit) b) := ha ▸ w322504.w253856 ψ _ o
  have w349351 := fun i => w322504.w391645 ψ (hψ Unit) o (k i).1
  have w983981 := fun i => w322504.w391645 ψ (hψ Unit) o (k i).2
  simp only [ha, hx, hy] at w349351 w983981
  rw [← hψ κ (w486073 t (fun i => if c i then x i else y i ⊞₂ b) α), w423369 ψ (hψ Unit)]
  have e : (fun i => w842033 ψ (hψ Unit) (if c i then x i else y i ⊞₂ b)) =
      fun i => if c i then x' i else y' i ⊞₂ w842033 ψ (hψ Unit) b :=
    funext fun i => by split_ifs <;> simp [w322504.w127528, hx, hy]
  rw [e, w152161, w152161]
  exact w855575 o o' x' y' (fun i => ⟨(k' i).1, w349351 i⟩) (fun i => ⟨(k' i).2, w983981 i⟩) _ _ α α

end w113612

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

theorem w185742 {R : Type} [CommRing R] {g : w666990 R} {d d' : ℕ} (h : w666990.w231743 g d) (hd : d ≤ d') :
    w666990.w231743 g d' := by
  refine ⟨fun l hl => h.1 l (hd.trans hl), fun l hl => ?_⟩
  rcases lt_or_ge l d with hl' | hl'
  · exact (h.2 l hl').trans (Finset.range_subset_range.2 hd)
  · rw [h.1 l hl']
    exact Finsupp.support_single_subset.trans (by simpa using hl)

theorem w279703 {g : w666990 (ZMod p)} {d : ℕ} (h : w666990.w231743 g d) :
    (w691908 p d).map g.1.toLinearMap ≤ w691908 p d := by
  conv_lhs => rw [w691908, Finsupp.supported_eq_span_single]
  rw [Submodule.map_span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact w139535.2 (h.2 i (by simpa using hi))

theorem w091567 {g : w666990 (ZMod p)} {d : ℕ} (h : w666990.w231743 g d) (h' : w666990.w231743 g⁻¹ d) :
    (w691908 p d).map g.1.toLinearMap = w691908 p d := by
  exact le_antisymm (w279703 h) fun v w573381 =>
    ⟨(g⁻¹).1 v, w279703 h' ⟨v, w573381, rfl⟩, g.1.apply_symm_apply v⟩

theorem w593109 (d d' : v954643 p) :
    span (ZMod p) {d + d'} ⊔ span (ZMod p) {d'} = span (ZMod p) {d} ⊔ span (ZMod p) {d'} := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [span_singleton_le_iff_mem]
  · exact add_mem (mem_sup_left (mem_span_singleton_self d))
      (mem_sup_right (mem_span_singleton_self d'))
  · simpa using sub_mem (mem_sup_left (mem_span_singleton_self (d + d')))
      (mem_sup_right (mem_span_singleton_self d'))

private theorem w240071 {u v : v954643 p} {φ : w042895 p} (hu : φ u ≠ 0) (w573381 : φ v = 0) :
    span (ZMod p) {u} ⊓ span (ZMod p) {v} = ⊥ := by
  refine eq_bot_iff.2 fun w ⟨hw, hw'⟩ => ?_
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hw
  obtain ⟨c', hc⟩ := mem_span_singleton.1 hw'
  have e := congrArg φ hc
  rw [map_smul, map_smul, w573381, _root_.smul_zero, smul_eq_mul] at e
  simp [(mul_eq_zero.1 e.symm).resolve_right hu]

def Tag.v121055 (d₀ : ℕ) : Tag p → Submodule (ZMod p) (v954643 p)
  | .inl d => span (ZMod p) {d}
  | .inr φ => LinearMap.ker φ.1 ⊓ w691908 p d₀

def Tag.w098372 (d₀ : ℕ) : Tag p → Prop
  | .inl d => d ∈ w691908 p d₀
  | .inr φ => ∀ i, d₀ ≤ i → φ.1 (Finsupp.single i 1) = 0

theorem Tag.w405775 : ∀ τ : Tag p, ∀ᶠ d₀ in atTop, τ.w098372 d₀ := by
  rintro (d | ⟨φ, hφ⟩)
  · exact w961784 d
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hφ.2
    filter_upwards [eventually_ge_atTop N] with d₀ hd i hi using hN i (hd.trans hi)

theorem Tag.w098372.v796781 {d₀ : ℕ} : ∀ {τ : Tag p}, τ.w098372 d₀ → τ.v121055 d₀ ≤ w691908 p d₀ := by
  rintro (d | φ) h
  · exact (span_singleton_le_iff_mem _ _).2 h
  · exact inf_le_right

theorem Tag.w027184 {d₀ : ℕ} {g : w921064 p} (hg : (w691908 p d₀).map g.1.toLinearMap = w691908 p d₀) :
    ∀ τ : Tag p, (τ.move g).v121055 d₀ = (τ.v121055 d₀).map g.1.toLinearMap := by
  rintro (d | φ)
  · simp [Tag.move, Tag.v121055, Submodule.map_span]
  · rw [Tag.move, Tag.v121055, Tag.v121055, Submodule.map_inf _ g.1.injective, hg,
      Submodule.map_equiv_eq_comap_symm, LinearMap.ker_comp]

variable {G : w583508 W j} (T : w860538 (w596133 W j) (w071100 G)) [W.IsDense] {D : v873289 W} {η l : ℝ}
  (h : w478944 p η l) (hG : w767388 D η l j G)

include h hG

theorem w571548 {d₀ : ℕ} {g : w234091 p j} (hg : w666990.w231743 g d₀) {g' : v954643 p ≃ₗ[ZMod p] v954643 p}
    (lift : ∀ a, g' (w135277 a) = w135277 (g.1 a)) {w053045 w815867 : Submodule (ZMod p) (v954643 p)}
    (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) (e : w815867 = w053045.map g'.toLinearMap) :
    T.b.w392085 g (w982633 T w053045) = w982633 T w815867 ∧ T.b.w392085 g (w858857 T d₀ w053045) = w858857 T d₀ w815867 := by
  have hρ : ∀ d, d₀ ≤ d → (w596133 W j).w392085 g (w332852 G w053045 d) = w332852 G w815867 d := fun d hd => by
    rw [w482659]
    exact w054338 h hG (hB.trans (w237055 hd)) (w185742 hg hd) fun a => by
      rw [← lift, e]; simp [mem_map_equiv]
  have ev := (eventually_ge_atTop d₀).mono hρ
  refine ⟨?_, by rw [w858857, w858857, w860538.w250846, hρ d₀ le_rfl]⟩
  rw [w982633, w982633, T.w125144 g _ (w305012 h hG hB)]
  exact T.w321749 ((w305012 h hG hB').congr (ev.mono fun _ e => e.symm)) ev

theorem w668848 {d₀ : ℕ} : ∀ {τ : Tag p}, τ.w098372 d₀ →
    Sum.elim (fun d => w982633 T (span (ZMod p) {d})) (fun φ => T.w779923.w392085 (w096572 D η l G φ.1)) τ =
      if τ.isLeft then w982633 T (τ.v121055 d₀) else w858857 T d₀ (τ.v121055 d₀) ⊞₂ w202753 T D η l d₀ := by
  rintro (d | φ) hb
  · rfl
  · exact w096195 T h hG φ.2 hb

theorem w172235 :
    w736978 (Sum.elim (fun d => w982633 T (span (ZMod p) {d})) fun φ => T.w779923.w392085 (w096572 D η l G φ.1))
      (Tag.move (p := p)) := by
  intro g ι κ _ _ t a α
  obtain ⟨d₀, ha, ha', hi, hi'⟩ := ((eventually_all.2 fun i => Tag.w405775 (a i)).and
    ((eventually_all.2 fun i => Tag.w405775 (Tag.move g (a i))).and
    ((w666990.w902114 (⟨g.1, g.2⟩ : w666990 (ZMod p))).and
      (w666990.w902114 (⟨g.1, g.2⟩ : w666990 (ZMod p))⁻¹)))).exists
  have w057948 := w091567 hi hi'
  obtain ⟨b, -, hb, hl⟩ := w045009 (p := p) (n := j)
  obtain ⟨G', hG', w660186⟩ := hl _ d₀ hi
  have lift : ∀ a, g.1 (w135277 a) = w135277 (G'.1 a) := fun a => by rw [← hb, hG']
  have s := fun i => Tag.w098372.v796781 (ha i)
  have s' := fun i => Tag.w098372.v796781 (ha' i)
  have mv := fun i => w571548 T h hG w660186 lift (s i) (s' i) (Tag.w027184 w057948 (a i))
  have left : ∀ τ : Tag p, (τ.move g).isLeft = τ.isLeft := by rintro (_ | _) <;> rfl
  have pe' := fun i => w668848 T h hG (ha' i)
  simp only [left] at pe'
  simp only [fun i => w668848 T h hG (ha i), pe']
  exact w969651 (T.b.hom G') (T.b.w553964 G') (w637344 T h hG d₀)
    (w571548 T h hG w660186 lift le_rfl le_rfl w057948.symm).2 (fun i => (mv i).1) (fun i => (mv i).2)
    (fun i => ⟨w803567 T h hG (s i), w157811 T h hG (s i)⟩)
    (fun i => ⟨w803567 T h hG (s' i), w157811 T h hG (s' i)⟩)
    (fun i => (a i).isLeft = true) t α

theorem w905175 {d : v954643 p} {φ : w042895 p} (hφ : w736061 p φ) (hd : φ d ≠ 0) :
    w560912.w880964 (w982633 T (span (ZMod p) {d})) (T.w779923.w392085 (w096572 D η l G φ)) := by
  obtain ⟨d₀, hd₀, hb⟩ := ((w961784 d).and (Tag.w405775 (.inr ⟨φ, hφ⟩))).exists
  have hB := (span_singleton_le_iff_mem _ _).2 hd₀
  rw [w096195 T h hG hφ hb]
  refine w769271 T h hG hB inf_le_right (eq_bot_iff.2 ?_)
    (w603535 hB (mem_span_singleton_self d) hd)
  rintro v ⟨w573381, hv', -⟩
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 w573381
  simp_all [LinearMap.mem_ker]

theorem w862558 :
    w559904 (fun d => w982633 T (span (ZMod p) {d})) fun φ => T.w779923.w392085 (w096572 D η l G φ) := by
  have z : (0 : ℕ) < 2 := two_pos
  have w : (1 : ℕ) < 2 := one_lt_two
  have hb : ∀ k, k < 2 → ∀ i, 2 ≤ i → w864331 p k (Finsupp.single i 1) = 0 :=
    fun k hk i hi => (w049190 k i).trans (if_neg (by omega))
  have H0 := w096195 T h hG (w689043 0) (hb 0 z)
  have H1 := w096195 T h hG (w689043 1) (hb 1 w)
  have w722008 := w096195 T h hG w296495 (d₀ := 2) fun i hi => by
    simp [hb 0 z i hi, hb 1 w i hi]
  have m : ∀ i, i < 2 → span (ZMod p) {e p i} ≤ w691908 p 2 :=
    fun i hi => (span_singleton_le_iff_mem _ _).2 (w200376 hi)
  have w217705 : ∀ i k, i ≠ k → k < 2 → e p k ∈ LinearMap.ker (w864331 p i) ⊓ w691908 p 2 :=
    fun i k hik hk => ⟨by simp [LinearMap.mem_ker, w049190, hik], w200376 hk⟩
  have w821985 := w603535 inf_le_right (w217705 0 1 zero_ne_one w) (φ := w864331 p 1) (by simp [w049190])
  have w231040 := w240071 (φ := w864331 p 0) (u := e p 0) (v := e p 1) (by simp [w049190])
    (by simp [w049190])
  have w511031 := w984175 T h hG (m 0 z) (m 1 w) w231040
  refine ⟨?_, w172235 T h hG, fun c d hc => ?_, fun c φ hc hφ => ?_, w076317 T h hG (m 0 z),
    w905175 T h hG (w689043 0) (by simp [w049190]), w511031, ?_, ?_, ?_, ?_⟩
  · rw [span_singleton_eq_bot.2 rfl, w490259 T h hG]
  · rw [span_singleton_smul_eq (isUnit_iff_ne_zero.2 hc)]
  · obtain ⟨d₀, hd⟩ := (Tag.w405775 (.inr ⟨φ, hφ⟩ : Tag p)).exists
    have hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0 := hd
    rw [w096195 T h hG ((w421896 hc).2 hφ) (fun i hi => by simp [hd i hi]), w096195 T h hG hφ hd,
      LinearMap.ker_smul _ _ hc]
  · have o := w905175 T h hG (w689043 1) (d := e p 1) (by simp [w049190])
    have n0 : 0 ≤ w530770 (w982633 T (span (ZMod p) {e p 0})) (T.w779923.w392085 (w096572 D η l G (w864331 p 1))) := by
      rw [H1]
      exact w914994 T h hG
        ((span_singleton_le_iff_mem _ _).2 (w217705 1 0 one_ne_zero z)) inf_le_right
    linarith [w560912.w880964.w572674 o (w982633 T (span (ZMod p) {e p 0}))]
  · rw [H0, H1]
    exact w488959 T h hG inf_le_right inf_le_right w821985
  · have w628058 : span (ZMod p) {e p 0 + e p 1} ≤ w691908 p 2 :=
      (span_singleton_le_iff_mem _ _).2 (add_mem (w200376 z) (w200376 w))
    rw [w887612 T h hG w628058 (m 1 w) (w240071 (φ := w864331 p 0) (by simp [w049190]) (by simp [w049190])),
      w887612 T h hG (m 0 z) (m 1 w) w231040, w593109]
  · have w272534 := (sup_comm _ _).trans (w603535 inf_le_right (w217705 1 0 one_ne_zero z)
      (φ := w864331 p 0 + w864331 p 1) (by simp [w049190]))
    have w728289 : LinearMap.ker (w864331 p 0 + w864331 p 1) ⊓ w691908 p 2 ⊓ (LinearMap.ker (w864331 p 1) ⊓ w691908 p 2)
        = LinearMap.ker (w864331 p 0) ⊓ w691908 p 2 ⊓ (LinearMap.ker (w864331 p 1) ⊓ w691908 p 2) := by
      ext v
      simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> simp_all
    rw [w722008, H1, H0, w362074 T h hG inf_le_right inf_le_right,
      w362074 T h hG inf_le_right inf_le_right, w272534, w821985, w728289]

end w357961.w534253.w357961.w080701.w855494
