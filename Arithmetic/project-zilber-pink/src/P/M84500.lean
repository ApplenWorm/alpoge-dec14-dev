import P.M40755
import P.M86607
import P.M90560
import P.M11738
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.X
open Matrix w063846 K w559729 IsLocalRing MvPowerSeries
open w933418 (w940399 v159054 v083616 w289150 Over)
open w476069.w413174 (w147120)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L M N d : ℕ} {r : w682062 e.toLoc} {𝔞 : w691908 r N} {P P' Q Q' : w300491 e}
namespace w659710
open w581521.w380013.X.w384498
variable (κ : w659710 e)
include κ
theorem w391022 (w042884 : w491688 (rfl : w030203 = w386815 (w185926 := _) (Sₜ := _) _) e) (w599590 : w084715 e) (w398810 : w322545 e) (w706241 : w539071 e) (f : w196953 P 𝔞.h 𝔞.b)
    {a a' : w289150 e.w 𝒞 e.s 3} {x x'} (s : 𝔞.v155653 a a' x x' P Q) : w196953 Q (e.w539019 𝔞.b N 𝔞.h') 𝔞.b := by
  have b := κ.w980970 w042884 f
  obtain ⟨ha, ha', m, m', z, k, z', k', rfl, rfl, ⟨F, E₀, w737203, w₀⟩, ⟨F', W'⟩, l⟩ := s
  obtain ⟨d, i, I, π, R⟩ := κ.w293067 r N 𝔞
  obtain ⟨t, ev, v⟩ := R.ex
  obtain ⟨y, Y, n, ty, -, h⟩ := R.w756910 1 (Nat.coprime_one_left p) a ha a' ha' _ _ _ _ _ _ _ l F F'
  obtain ⟨α, _, hk, c, E, E', o, o', q⟩ := h t ev v
  let j := e.w.V.subtype.comp e.ι
  have A := (w838122.1 F).1
  have A' := (w838122.1 F').1
  have wf := κ.w348426 r N 𝔞
  obtain ⟨g₁, m₁, q₁⟩ := w706241 _ α _ _ hk (w890820 (L := 1) hk c (w459576 m' (w520097 κ.v371353 m))) (a'.fr _ _ _ o').2.1
  obtain ⟨g₂, m₂, q₂⟩ := e.w369873.w857745 _ _ a ha a' ha' _ _ _ _ _ _ o o'
  obtain ⟨g₃, m₃, q₃⟩ := w651492 (w556983 (κ.w241234 w599590 b).1 (r.φ₁ ^ N)) (w695322 (φ := r.φ₁) (κ.w241234 w599590 b).2 N) ℂ
    (e.w.V.subtype.comp (ev.comp i))
  have m₄ : (k.map (ev.comp i)).map e.w.V.subtype ∈ w476069.G e.H ⊤ ⊤ := κ.w134997 w599590 (w179757 A _) (w179757 A (e.ι.comp constantCoeff))
    (fun _ _ => (R.ev t ev v).2.2 _) (by
      obtain ⟨k₃, -, -, u, c₃, x₃, t₃, -⟩ := f
      obtain ⟨E₃, w165681, w₃⟩ := w627938 κ.v371353 t₃ m
      obtain ⟨g, w894435, rfl⟩ := e.w369873.w857745 _ _ a ha c₃ t₃.1 _ _ _ _ _ _ w737203 w165681
      exact κ.w612557 j (w147120 e.K.subtype v224196 (fun _ _ => trivial) wf.2.1.1) ((v745273 w737203 ((Matrix.mul_assoc _ _ _).trans
        (w₃.symm.trans w₀))).trans (v338785 _ _ _) ▸ mul_mem (w147120 e.K.subtype v224196 (fun _ _ => trivial) u) w894435))
  obtain ⟨w959806, w234395⟩ := κ.w609755 ha' R.pd n ty
  have w825593 : (Y.map ev).map e.w.V.subtype ∈ w476069.G e.H ⊤ ⊤ := κ.w134997 w599590 (w179757 w959806 _) (w179757 w835229 ev)
    (fun s s' => map_sub ev _ _ ▸ w116545 ev (R.ev t ev v).1 (w234395 s s') : ∀ s s', ev (Y s s') - ev ((1 : w427199 _ _) s s') ∈ _)
    (by rw [Matrix.map_map, Matrix.map_one _ (by simp) (by simp)]; exact one_mem _)
  rw [q₁, show E' = g₂ * E from q₂, ← Matrix.mul_assoc, ← Matrix.smul_mul] at q
  have q := v745273 o q
  simp only [Matrix.map_mul] at q
  rw [show (((w684781 r.φ₁ 𝔞.G 𝔞.Γ N).map i).map ev).map e.w.V.subtype = _ from q₃, mul_smul_comm, smul_mul_assoc, mul_smul_comm, two_mul] at q
  have w321962 := κ.w134997 w599590 (w179757 (w860305 A') (e.ι.comp constantCoeff)) (w179757 (w860305 A') (ev.comp i)) (fun _ _ => w988352 (R.ev t ev v).2.2 _)
    (κ.w567288 j m₃ (κ.w567288 j m₄ (κ.w612557 j w825593 (smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 v387606.ne_zero)) q ▸ mul_mem m₁ m₂))))
  obtain ⟨φ, w384715, A₀, B₀, G₁, fb, cm⟩ := w926592 F' constantCoeff (w824616 r)
  have w572567 := w147120 e.W.subtype (κ.w731930 (.id _)) (A' := e.W.toSubring) (fun w _ => w.2) (κ.w612557 (.id _) (h := k'.map constantCoeff)
    (w398810 _ (w179757 (w860305 A') constantCoeff).1 w321962) (by rw [w769529 (w433939 A'), nonsing_inv_mul _ (w433939 A₀)]; exact one_mem _))
  have wf := w741754 b wf.2.2 N
  exact ⟨_, w572567, w384863 B₀ _, mul_mem wf.1 (w674759 w572567), a', _, ⟨ha', ⟨W'.elim fun _ h => w642268 h.1, m'.1⟩, Q, eq_refl, m', W'⟩, φ, G₁, w384715, fb,
    w381194 wf.2.2 (w517852 r _ N ▸ cm)⟩
theorem w028572 (h : 𝔞.w588642 M P Q) {k} (m : k ∈ w784683 D p (3 * M ^ 2)) : 𝔞.w588642 M P (Q.v475459 k) :=
  let ⟨_, _, a, a', x, x', s, t, w⟩ := h; ⟨_, _, a, a', x, x', s, w344974 t k, κ.w404108 w m⟩
variable (exs : w491688 (rfl : w008462 = w386815 (w185926 := _) (Sₜ := _) _) e) (f : w196953 P 𝔞.h 𝔞.b) (m : P.a ∈ w784683 D p 3) (c : M.Coprime p)
include exs f m c
theorem w922289 : ∃ Q : w300491 e, Q.a ∈ w784683 D p 3 ∧ 𝔞.w588642 M P Q := by
  obtain ⟨a, ha, x, E, o⟩ := e.w369873.cover _ _ (c.pow_left 2) (w861810 f).1
  obtain ⟨x, -, rfl, -⟩ := κ.w187917 f (κ.w348426 r N 𝔞).2.1 m c ha o
  obtain ⟨a', x', Q, s⟩ := exs r κ.w603763 N 𝔞 P f m M c a ha x _ o
  exact ⟨Q, s.2.2.2.1, P, Q, a, a', x, x', eq_refl, eq_refl, s⟩
variable (m' : Q.a ∈ w784683 D p 3)
include m'
theorem v105279 (c' : d.Coprime p) (h : 𝔞.w588642 (M * d) P Q) {α α' θ} (k : w940399 D D d α) (k' : w940399 D D d α') (n : P'.a ∈ w784683 D p 3)
    (n' : Q'.a ∈ w784683 D p 3) (u : P'.y = v159054 α P.y ∧ P'.a = w342685 p α * P.a * θ ∧ P'.E * v083616 α = P.E)
    (v : Q'.y = v159054 α' Q.y ∧ Q'.a = w342685 p α' * Q.a * θ ∧ Q'.E * v083616 α' = Q.E) : 𝔞.w588642 M P' Q' := by
  have cp := c.pow_left 2
  obtain ⟨b, hb, z, E, o⟩ := e.w369873.cover _ _ cp (e.w236842 _ _ _ k (w861810 f).1)
  obtain ⟨b', hb', z', E', o'⟩ := e.w369873.cover _ _ cp (e.w236842 _ _ _ k' (w530947 h).1)
  obtain ⟨a, ha, x, η, g, _, w, -, s⟩ := w548916 (L := 3 * (M * d) ^ 2) hb (by ring) cp c' k ((w861810 f).1.elim fun _ h => h.1) o
  obtain ⟨a', ha', x', η', g', _, w', -, s'⟩ := w548916 (L := 3 * (M * d) ^ 2) hb' (by ring) cp c' k' ((w530947 h).1.elim fun _ h => h.1) o'
  obtain ⟨x, x', -, -, t⟩ := κ.w967084 exs (c.mul_left c') f h m m' ha ha' w w'
  exact ⟨_, _, b, b', _, _, eq_refl, eq_refl, κ.w183905 t hb hb' c' (mul_pow M d 2).symm.dvd k k' s s' n n' u v⟩
theorem w892401 {M₀} (l : M₀ ∣ M) (h : 𝔞.w588642 M P Q) : 𝔞.w588642 M₀ P Q := by
  obtain ⟨d, rfl⟩ := l
  have k : w940399 D D d 1 := w089934 (w399798 c.coprime_mul_left)
  exact κ.v105279 (θ := 1) exs f m c.coprime_mul_right m' c.coprime_mul_left h k k m m' w828371 w828371
theorem w777632 (h : 𝔞.w588642 M P Q) : ∃ a a' x x', 𝔞.v155653 (L := 3 * M ^ 2) a a' x x' P Q := by
  obtain ⟨a, ha, x, E, o⟩ := e.w369873.cover _ _ (c.pow_left 2) (w861810 f).1
  obtain ⟨a', ha', x', E', o'⟩ := e.w369873.cover _ _ (c.pow_left 2) (w530947 h).1
  obtain ⟨x, x', -, -, t⟩ := κ.w967084 exs c f h m m' ha ha' o o'
  exact ⟨a, a', x, x', t⟩
theorem w565235 (h : 𝔞.w588642 M P Q) (n : Q'.a ∈ w784683 D p 3) (h' : 𝔞.w588642 M P Q') {γ} (u : γ ∈ D.w499190 3) (y : Q'.y = v159054 (w430843 γ) Q.y) :
    w929197 M (w342685 p (w430843 γ) * Q.a) Q'.a := by
  obtain ⟨a, a', x, x', s⟩ := κ.w777632 exs f m c m' h
  obtain ⟨_, o⟩ := (w871327 s).1
  obtain ⟨b, hb, z, E', o'⟩ := e.w369873.cover _ _ (c.pow_left 2) (w530947 h').1
  obtain ⟨_, z, q, -, t⟩ := κ.w967084 exs c f h' m n s.1 hb o o'
  obtain ⟨k, mk, t⟩ := κ.w421743 (c.pow_left 2) s (w462661 q ▸ t)
  obtain ⟨δ, v, y', w, -⟩ := w782293 κ.v371353 t m' (w459576 n (w966360 mk (dvd_mul_right _ _)))
  have := v456095 κ.v371353 (w530947 h).1 (mul_mem (inv_mem u) v) (by
    rw [w697218, w354353, ← y', ← w002485]; exact (w081288 (w316940 u)).symm.trans (congrArg _ y.symm))
  rw [w697218, ← w002485] at this
  rw [w531663 κ.v371353 (w459576 (w031279 u) m') n, right_inv_eq_right_inv (w840396 (w316940 u)) this, ← w, w300491.v475459, ← mul_assoc, w994853 κ.v371353 n.1, one_mul]
  exact w966360 mk ((dvd_pow_self M two_ne_zero).mul_left 3)
omit c
theorem v911437 (h : 𝔞.w588642 1 P Q) (n : Q'.a ∈ w784683 D p 3) (h' : 𝔞.w588642 1 P Q') : ∃ k ∈ w784683 D p 3, Eq Q (Q'.v475459 k) := by
  have c := Nat.coprime_one_left p
  obtain ⟨a, a', x, x', s⟩ := κ.w777632 exs f m c m' h
  obtain ⟨_, o⟩ := (w871327 s).1
  obtain ⟨b, hb, z, E', o'⟩ := e.w369873.cover _ _ (c.pow_left 2) (w530947 h').1
  obtain ⟨_, z, q, -, t⟩ := κ.w967084 exs c f h' m n s.1 hb o o'
  obtain rfl := w462661 q
  obtain ⟨k, mk, t⟩ := κ.w421743 (c.pow_left 2) s t
  exact ⟨k, w966360 mk (dvd_mul_right _ _), t⟩
omit m'
theorem w882243 : ∃ Q : w300491 e, Q.a ∈ w784683 D p 3 ∧ ∀ M : ℕ, M.Coprime p → 𝔞.w588642 M P Q := by
  obtain ⟨Q, m', h⟩ := κ.w922289 exs f m (Nat.coprime_one_left p)
  have : ∀ M : ℕ, M.Coprime p → ∃ u ∈ w784683 D p 3, 𝔞.w588642 M P ⟨Q.y, u, Q.E⟩ := fun M c => by
    obtain ⟨Q', n, h'⟩ := κ.w922289 exs f m c
    obtain ⟨k, mk, t⟩ := κ.v911437 exs f m n (κ.w892401 exs f m c n (one_dvd M) h') m' h
    exact ⟨_, w459576 m' mk, w272914 h' eq_refl t⟩
  choose! u mu hu using this
  have g1 : w430843 (1 : w473129 D.n) = 1 := w086039
  obtain ⟨a, ha⟩ := K.v054060 v387606 u fun M M' _ c l => by
    have c₀ := c.coprime_dvd_left l
    simpa only [g1, w410623, one_mul] using κ.w565235 exs f m c₀ (mu M c₀) (hu M c₀) (mu M' c)
      (κ.w892401 exs f m c (mu M' c) l (hu M' c)) (one_mem _) (by rw [g1, w221738])
  have i := w520097 κ.v371353 m
  have n := w459576 (w791687 κ.v371353 (κ := a * P.a⁻¹) fun M c => by
    obtain ⟨_, _, _, _, -, -, -, -, _, _, _, _, -, -, -, -, _, _, -, ψ⟩ := κ.w777632 exs f m c (mu M c) (hu M c)
    obtain ⟨α, k, t⟩ := w500788 (fun z => r.w318654.2.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 z))) ψ
    exact ⟨α, k, w206640.2 fun q => ((w206640.1 t q).mono (w631263 q ((dvd_pow_self M two_ne_zero).mul_left 3))).trans
      ((w206640.1 (ha M (w399798 c) c) q).w040872 (w238908 (norm_nonneg _)) (norm_nonneg _) (w367226 (mu M c)) (w367226 i)),
      w890820 k t (w459576 (mu M c) i)⟩) m
  rw [mul_assoc, w994853 κ.v371353 m.1, mul_one] at n
  refine ⟨⟨Q.y, a, Q.E⟩, n, fun M c => ?_⟩
  have c' := (w915672 κ.v371353).mul_left (c.pow_left 2)
  have := κ.w028572 (κ.w892401 exs f m c' (mu _ c') ((dvd_pow_self M two_ne_zero).mul_left 3) (hu _ c'))
    ((w531663 κ.v371353 n (mu _ c')).1 (w206640.2 fun q => (w206640.1 (ha _ (w399798 c') c') q).symm))
  rwa [w300491.v475459, ← mul_assoc, w282462 κ.v371353 (mu _ c').1, one_mul] at this
omit m
theorem tow (w042884 : w491688 (rfl : w030203 = w386815 (w185926 := _) (Sₜ := _) _) e) (w599590 : w084715 e) (w398810 : w322545 e) (w706241 : w539071 e) :
    (∃ Q, 𝔞.v568754 P Q) ∧ ∀ Q Q', 𝔞.v568754 P Q → 𝔞.v568754 P Q' → Eq Q Q' := by
  obtain ⟨P', t, m⟩ := w962608 f
  have f' := w065145 t f
  have c := Nat.coprime_one_left p
  refine ⟨?_, fun Q Q' s s' => ?_⟩
  · obtain ⟨Q, n, h⟩ := κ.w882243 exs f' m
    obtain ⟨a, a', x, x', s⟩ := κ.w777632 exs f' m c n (h 1 c)
    exact ⟨Q, f, κ.w391022 w042884 w599590 w398810 w706241 f' (a := a) (a' := a') s, fun M c => w272914 (h M c) (w237871 t) eq_refl⟩
  obtain ⟨T, u, n⟩ := w962608 s.2.1
  obtain ⟨T', u', n'⟩ := w962608 s'.2.1
  obtain ⟨k, mk, v⟩ := κ.v911437 exs f' m n (w272914 (s.2.2 1 c) t u) n' (w272914 (s'.2.2 1 c) t u')
  obtain ⟨γ, g, y, -, w⟩ := w782293 κ.v371353 v n (w459576 n' mk)
  exact v475396 u (v475396 (w007758 (Q := T') g ⟨y, (w773678 v387606 κ.v371353 fun M l => κ.w565235 exs f' m l.2.2 n (w272914 (s.2.2 M l.2.2) t u) n'
    (w272914 (s'.2.2 M l.2.2) t u') g y).symm, w⟩) (w237871 u'))
omit f
theorem w432074 (red : w491688 (rfl : w450873 = w386815 (w185926 := _) (Sₜ := _) _) e) (w042884 : w491688 (rfl : w030203 = w386815 (w185926 := _) (Sₜ := _) _) e) (gi : e.w611110 ⊆ w234091 D p)
    (w086941 : ∀ a ∈ w234091 D p, ∃ d α, Nat.Coprime d p ∧ w940399 D D d α ∧ (w342685 p α)⁻¹ * a ∈ w784683 D p 3) (s : 𝔞.v568754 P Q) {θ} (u : θ ∈ e.w611110) :
    𝔞.v568754 (P.v475459 θ) (Q.v475459 θ) := ⟨κ.w864332 red w042884 s.1 u, κ.w864332 red w042884 s.2.1 u, fun M c => by
  obtain ⟨P', t, m⟩ := w962608 s.1
  obtain ⟨Q', t', m'⟩ := w962608 s.2.1
  obtain ⟨d, α, c₁, k, n⟩ := w086941 _ (w893178 m.1 (gi u))
  obtain ⟨d', α', c₂, k', n'⟩ := w086941 _ (w893178 m'.1 (gi u))
  rw [w803080 k] at n
  rw [w803080 k'] at n'
  have c₃ := c₁.mul_left c₂
  have l := w514161 (w991288 k) k'.1
  have l' := mul_comm d' d ▸ w514161 (w991288 k') k.1
  exact w272914 (κ.v105279 (P' := v481252 _ (P'.v475459 θ)) (Q' := v481252 _ (Q'.v475459 θ)) exs (w065145 t s.1) m c m' c₃ (w272914 (s.2.2 _ (c.mul_left c₃)) t t')
    l l' n n' ⟨rfl, (mul_assoc _ _ _).symm, w337390 l⟩ ⟨rfl, (mul_assoc _ _ _).symm, w337390 l'⟩)
    (w237871 (v475396 (w344974 t θ) (w747903 l c₃))) (w237871 (v475396 (w344974 t' θ) (w747903 l' c₃)))⟩
end w659710
theorem w466777 (k : w386815 (w185926 := (w399838.Y.v836415 10)) (Sₜ := w399838.Y.w632472.top) fun e => w473265 e → w659710 e) (exs : w008462) (w042884 : w030203) (w599590 : w386815 (w185926 := (w399838.Y.v836415 3)) (Sₜ := w399838.Y.w632472.top) w084715) (w398810 : w386815 (w185926 := (w399838.Y.v836415 5)) (Sₜ := w399838.Y.w632472.top) w322545) (w706241 : w386815 (w185926 := (w399838.Y.v836415 7)) (Sₜ := w399838.Y.w632472.top) w539071) : w420433 := w581521.w380013.w672527.up (
  (k.v873474 (w386815.v873474 exs (w386815.v873474 w042884 (w599590.v873474 (w398810.v873474 w706241))))).mono fun _ ⟨κ, a, b, c, d, g⟩ _ w603763 _ _ _ f => (κ w603763).tow a f b c d g)
theorem w569551 (k : w386815 (w185926 := (w399838.Y.v836415 10)) (Sₜ := w399838.Y.w632472.top) fun e => w473265 e → w659710 e) (exs : w008462) (red : w450873) (w042884 : w030203) (grp : w843167) : w429244 := w581521.w380013.w672527.up (
  (k.v873474 (w386815.v873474 exs (w386815.v873474 red (w386815.v873474 w042884 (w561659 grp))))).mono fun _ ⟨κ, a, b, c, _, g⟩ _ w603763 _ _ _ _ s =>
    ⟨fun _ => (κ w603763).w432074 a b c g.2.1 (fun a h => (g.2.2.1 a h).2) s, fun _ => w044926 (κ w603763).tow613442 c s⟩)
end w581521.w380013.X
