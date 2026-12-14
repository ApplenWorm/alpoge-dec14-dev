import P.M24680
import P.M80517
import P.M34315
import P.M97688
import P.M03807
import P.M43573
import P.M47665
import P.M06815

set_option autoImplicit false
noncomputable section
namespace w399838.w930260
open w581521
variable {R : ℕ} {D : w063846} {y : w295602 D.n ℝ} {t : Fin 2 → w427199 D.n ℚ}
theorem w930907 (h : w424436.w989857 R D y t) : (w065886 D y t).p R :=
  let ⟨s, J, j, E, r, A, P, a, b, c, d, e⟩ := h.2.1
  ⟨⟨w428210.2 s, R, le_rfl, J, j, E, r, A, P, a, b, c, d, e.1, e.2⟩, h.2.2.1, fun i => w448644.2 (h.2.2.2 i)⟩
theorem w004035 {s H φ c} (h : w424436.w538744 R D s H φ c) : (w381933 H φ c).p R := ⟨w428210.2 h.2.1, w448644.2 h.2.2.1, h.2.2.2⟩
theorem w353502 (h : w424436.w230289 R D y t) : w926680.w230289 D y t ∧ (w430761 D y t).p R :=
  let ⟨m, ρ, ψ, a, z, e, d⟩ := h
  ⟨⟨m, ρ, ψ, a, z, e, d.w996675.1⟩, w930907 d.w996675.2, R, le_rfl, m, ρ, ψ, a, z, e, d.w996675.1, ⟨w930907 d.w996675.2, d.sz.1, fun i => w448644.2 (d.sz.2.1 i),
    w448644.2 d.sz.2.2.1, w448644.2 d.sz.2.2.2.1, fun p => d.sz.2.2.2.2.1 p.1 p.2, fun i => w448644.2 (d.sz.2.2.2.2.2 i)⟩, fun i =>
    let ⟨H, φ, c, y', t', h1, h2, v⟩ := d.sub i
    ⟨H, φ, c, y', t', h1.1, h2.1, ⟨w930907 h2, w004035 h1⟩, fun j => let ⟨H', φ', c', e', g1, g2, w731638, w969539⟩ := v j
      ⟨H', φ', c', e', g1.1, g2, w731638, w969539.1, w004035 g1, w448644.2 w969539.2.1, R, le_rfl, w969539.2.2⟩⟩⟩
theorem w321299 (w059037 : w632733.w363655) {F : ℕ → ℕ} (g : w265480 F) : X.w411425 (w733626 F) := fun n R b l => (w632733.w452652.w327310 b w059037 l).imp fun _ h =>
  ⟨h.1.trans (((ack_mono_right 6).iterate 18 (J.v124077 g R)).trans (w693945.w620359 g (by decide))), h.2⟩
theorem w816326 [Sc] {S : w911996} (w130284 : v783488.w832119) (w059037 : w632733.w363655) (w846178 : w926680.w486546 S) (w425014 : W.w275580 S) (w925231 : w581521.w006228) (pr : w926680.w487890) (w807418 : w632733.w050716)
    (w287158 : w632733.w192061) (sc : w632733.w308928) (w707046 : w632733.w412175) (tb : W.w395854) (w321856 : w632733.w696546) (w537118 : w632733.w129353) (em : w926680.w878285) (w302158 : w926680.w416958) (zp : w643685.w451561)
    (w691979 : w569026.w407491) (fa : w926680.w432946) (w080424 : w569026.w318649) : X.w930344 (w779882 (v836415 105)) S := by
  rintro D n R ⟨y, t, c⟩ d l
  obtain ⟨cr, z⟩ := w353502 c
  have b : w524132 R := (w428210.1 z.1.1.1).1
  have cut : w926680.v468098 D y t := let ⟨_, _, _, _, _, _, h⟩ := cr; h.cut
  have m : ∀ k x, Nat.ble k (v836415 104) = true → w779882 k x ≤ w779882 (v836415 104) x := fun k x h => w894628 (Nat.le_of_ble_eq_true h) le_rfl
  have m' : ∀ k, Nat.ble k (v836415 104) = true → w779882 k R ≤ w779882 (v836415 104) (w779882 (v836415 104) R) := fun k h => (m k R h).trans (w214441 _ _)
  have u : ∀ {P : ℕ → Prop} k, Nat.ble k (v836415 104) = true → (∃ c ≤ w779882 k R, P c) → ∃ c ≤ w779882 (v836415 104) (w779882 (v836415 104) R), P c :=
    fun k h => .imp fun _ a => ⟨a.1.trans (m' k h), a.2⟩
  have v : ∀ {P : ℕ → Prop} k, Nat.ble k (v836415 104) = true → (∃ c ≤ A k R, P c) → ∃ c ≤ w779882 (v836415 104) (w779882 (v836415 104) R), P c :=
    fun k h => .imp fun _ a => ⟨a.1.trans ((w349825 k R).trans (m' k h)), a.2⟩
  obtain ⟨c₁, l₁, h⟩ := (zp D y t cr n).v651521 (R := R) ⟨z, l, trivial⟩
  obtain ⟨w₀, l₂, w579066, h⟩ := h.v651521 (R := R) ⟨z, l, trivial⟩
  obtain ⟨c₂, l₃, e⟩ := (em w₀ w579066 D y t cut n).v651521 (R := w779882 (v836415 104) R) ⟨(w065886 D y t).mono z.1 (w214441 _ _), l.trans (w214441 _ _), l₂⟩
  obtain ⟨c, lc, h⟩ := w632733.T.w110880 (w₀ := w₀) (b.trans (m' 0 rfl)) w130284 w059037 w846178 w425014 cut (l.trans (m' 0 rfl)) d
    ⟨c₁, le_trans l₁ (w214441 _ _), w579066, fun D ι X t a b c d M w B e f g => let ⟨r, z, w', v, h1, h2, h3, h4, h5⟩ := h D ι X t a b c d M w B e f g
      ⟨r, z, w', v, h1, h2, h3, h4, fun l y a b c d e => (h5 l y a b c d e).imp_right (.imp fun _ x => ⟨x.1, fun i => ⟨(x.2 i).1, (x.2 i).2⟩⟩)⟩⟩
    ⟨c₂, le_trans l₃ (m _ _ rfl), e.w570199.elim fun _ x => x⟩
    (u _ rfl (((w302158 D y t cut n).v651521 (R := R) ⟨z.1, l, trivial⟩).imp fun _ x => ⟨x.1, x.2.w570199.elim fun _ x => x⟩))
    (u _ rfl (((w691979 D y t cut n).v651521 (R := R) ⟨z.1, l, trivial⟩).imp fun _ x => ⟨x.1, x.2.w570199.elim fun _ x => x⟩))
    (v _ rfl (w632733.w769207 b w059037 pr l)) (v _ rfl (w632733.K.w581294 b w925231 w059037 pr w807418 w321856 w537118 l)) (v _ rfl (w632733.H.X.w712089 b w925231 w059037 pr w807418 w287158 sc w707046 tb w321856 w537118 l))
    (v _ rfl (w632733.w452652.w327310 b w059037 l)) (u _ rfl ((fa n).v651521 (R := R) l)) (u _ rfl ((w080424 n).v651521 (R := R) l))
  refine ⟨c, lc.trans ((w349825 99 _).trans ?_), h⟩
  rw [← w317782, ← w317782]
  exact w894628 (Nat.le_of_ble_eq_true rfl) le_rfl
end w399838.w930260
