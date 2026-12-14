import P.M39514
import P.M67857
import P.M01167
import P.M17472

set_option autoImplicit false
noncomputable section
namespace w399838.F.w074002
open w581521 w581521.w063846 w399838.U.v129527

theorem w754151 {n r M R k : ℕ} {L : w148367 n} {J J' : Fin n → ℝ} (m : J' ∈ v202846 L J) {θ' : Fin r → w196953 L J' → ℂ} {ζ C c} (a : v827334 L J' θ' M R ζ)
    (b : v475981 L J' θ' M ζ C k) (d : v519074 L J' θ' M c) : ∃ θ : Fin r → w196953 L J → ℂ, v827334 L J θ M R ζ ∧ v475981 L J θ M ζ C k ∧ v519074 L J θ M c := by
  have h := w126603 L m
  have h' := w082110 L m
  obtain ⟨θ, p, q⟩ : ∃ θ, w333690 L (v202846 L J) (w293545 L J) (w499190 L J) θ M R ζ ∧
      w500268 L (v202846 L J) (w293545 L J) θ = w500268 L (v202846 L J') (w293545 L J') θ' := by
    rw [← h, ← h', ← w085445 h]
    exact ⟨θ', (w482485 L).1 a, rfl⟩
  refine ⟨θ, (w482485 L).2 p, ?_⟩
  unfold v475981 w133511 w651722 v519074 w838303 at *
  rw [show v439092 L J θ = v439092 L J' θ' from q, ← h, ← w085445 h, ← w773417 h h', ← w450013 h h', ← w475269 h h',
    ← w676123 h, ← w869173 h]
  exact ⟨b, d⟩
theorem w433707 {F : ℕ → ℕ} (g : w265480 F) (h : ∀ R, w524132 R → F R ≤ ack 18 R) (s : ℕ) : F (F (F (s + 65536))) ≤ w927159 s := by
  have b : w524132 (s + 65536) := le_add_self
  have w747348 : w524132 (F (s + 65536)) := b.trans (w399838.J.v124077 g _)
  have u : s + 65536 ≤ ack 20 (s + 5) := by
    have := w399838.J.w531275 (m := 19) (i := 3) (by decide) (by decide) (s + 4)
    have := lt_ack_right (19 + 1) (s + 4)
    rw [ack_succ_succ]
    refine le_trans ?_ (ack_mono_left _ (show 2 ≤ 19 by decide))
    simp only [ack_two]
    omega
  have k : ∀ {x y}, x ≤ ack 20 y → ack 18 x ≤ ack 20 (y + 1) := fun l =>
    (ack_le_ack (by decide) l).trans_eq (ack_succ_succ 19 _).symm
  exact (h _ (w747348.trans (w399838.J.v124077 g _))).trans ((k ((h _ w747348).trans (k ((h _ b).trans (k u))))).trans (w399838.J.v104270 20 (by omega)))
theorem w038898 : Q.w424917 := fun sp fr cm F ok w222759 eq => by
  intro n L J M s m w942729 M0 w654583 l
  have g := ok.w779923.1.tow265480
  have b : w524132 (s + 65536) := le_add_self
  have r := w399838.J.v124077 g
  have w710186 : ∀ {x}, s ≤ x → v721114 L x := fun o => ⟨w942729.1.trans o, fun a j k => (w942729.2 a j k).trans (Int.ofNat_le.2 o)⟩
  obtain ⟨J', w630743, w367541⟩ := ok.w253539 n L _ b (w710186 le_self_add) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : w063846, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ w630743⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : w224615 D (F (s + 65536)) := ⟨b.trans (r _), w710186 (le_self_add.trans (r _)), w367541⟩
  have l : v080436 M (F (s + 65536)) := ⟨M0, w654583, l.trans (le_self_add.trans (r _))⟩
  obtain ⟨S, N, w597550⟩ := w801752 ok.w457948
  obtain ⟨a, a1, q, θ, ζ, z, w097175, t, w684624⟩ := w222759 D _ M _ sd (w597550 D) l
  have k := w374330 g ok.w779923.2 s
  have k' := w001584 (w927159 s)
  have b' : 65536 ≤ F (F (s + 65536)) := sd.1.trans (r _)
  obtain ⟨θ', u⟩ := w754151 w630743 (w267204 (b := w927159 s) w097175 (by omega)) (fin sp fr M0 w654583 z w097175 t (ok.w996675 D _ M _ sd (w597550 D) l)
    (ok.w040329 D _ M _ sd (w597550 D) l) (by omega) ((N.nm D M _ sd l).r.trans (ok.w779923.1.w085608 _)) (k.trans k') (by omega))
    (c := fun ω => w927159 (ω + s)) fun Γ u v T => ⟨fun ω ⟨B, c, d⟩ => by
      have o : F (s + 65536) ≤ F (ω + s + 65536) := g.mono (by omega)
      have o' : ω ≤ F (ω + s + 65536) := le_trans (by omega) (r _)
      obtain ⟨η, ⟨P, p⟩, 𝓔, x, y⟩ := w684624 _ T (b'.trans (g.mono o)) (eq D _ M _ (w424436.w959608 o sd) (w597550 D) ⟨M0, w654583, l.2.2.trans o⟩ Γ u v T
        ⟨B, fun a h i => (c a h i).trans (Nat.cast_le.2 o'), d⟩)
      have e := (g.le _).trans (w433707 g ok.w779923.2 (ω + s))
      have z : ∀ {σ} {P : MvPolynomial σ ℤ}, w117227 _ P → w117227 _ P := fun u => ⟨u.1.trans e, fun m => (u.2 m).trans (Nat.cast_le.2 e)⟩
      exact ⟨η, ⟨P, p.1, z p.2.1, p.2.2⟩, 𝓔, fun P h => z (x P h), y⟩, cm D M Γ M0 u v T⟩
  exact ⟨q, θ', ζ, u⟩

end w399838.F.w074002
