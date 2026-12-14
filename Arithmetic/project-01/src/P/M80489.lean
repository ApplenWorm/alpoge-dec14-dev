import P.M09621
import P.M23292

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w419881.w933832
open w419881.w688233 w419881.w688233.w707904

structure K : Prop where
  mor : w596725
  w710044 : w109268
  w698839 : w512857
  num : w181703
abbrev U (Γ : w632472) : w632472 := Γ.w427383 fun _ => Unit
abbrev N (Γ : w632472) : w632472 := Γ.w899098 fun _ => ℕ
variable {Γ Δ Θ : w632472} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, w707904 (ι a)] [∀ a, w707904 (κ a)] {P Q : Γ.α → Prop} {F G H : Γ.α → ℂ}
theorem v694194 (h : w418122 Γ P) (e : ∀ a, Q a ↔ P a) : w418122 Γ Q := h.imp fun _ h => ⟨h.1, fun a => (e a).trans (h.2 a)⟩
theorem w130284 (h : w193074 Γ F) (e : ∀ a, G a = F a) : w193074 Γ G := by rw [show G = F from funext e]; exact h
theorem w458657 {v : ∀ a, ι a} (h : w063846 Γ v) (v' : ∀ a, κ a) {g : ℕ → ℕ} (hg : Primrec g) (e : ∀ a, cd (v' a) = g (cd (v a))) : w063846 Γ v' := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨fun n => g (f n), hg.comp h1, fun a => (e a).trans (congrArg g (h2 a))⟩
theorem v597811 (v : ∀ a, ι a) (e : ∀ a, cd (v a) = 0) : w063846 Γ v := ⟨fun _ => 0, .const 0, e⟩
theorem v382633 (hL : Δ.L = Γ.L) (h : w418122 Γ P) {g : ℕ → ℕ} (hg : Primrec g) :
    ∃ R, w418122 Δ R ∧ ∀ a b, g (Δ.enc b) = Γ.enc a → Δ.arr b = Γ.arr a → (P a ↔ R b) := by
  obtain ⟨P', h1, h2⟩ := h
  refine ⟨fun b => P' (g (Δ.enc b)) (Δ.arr b), ⟨fun k t => P' (g k) t, ?_, fun _ => Iff.rfl⟩, fun a b e1 e2 => by simp only [h2, e1, e2]⟩
  rw [hL]
  exact Γ.L.w876644 P' g (fun _ n => n) h1 hg Primrec₂.right
theorem w610320 (t u : ℕ → ℂ) (n : ℕ) : w392675 t u (2 * n) = t n := by simp [w392675]
theorem w329752 (t u : ℕ → ℂ) (n : ℕ) : w392675 t u (2 * n + 1) = u n := by
  have : (2 * n + 1) / 2 = n := by omega
  simp [w392675, this]
theorem w720762 (z : Unit → ℂ) : Function.extend cd z 0 0 = z () := (inj (T := Unit)).extend_apply z 0 ()
theorem w780557 (z : Unit → ℂ) : Function.extend cd z 0 1 = 0 := Function.extend_apply' _ _ _ fun ⟨_, h⟩ => Nat.zero_ne_one h

namespace K
variable (k : K)
include k
theorem mid (Γ : w632472) : v838904 Γ Γ id := (k.mor Γ fun _ => Unit).1
theorem w382937 (Γ : w632472) (ι : Γ.α → Type) [∀ a, w707904 (ι a)] : v838904 Γ (Γ.w899098 ι) Sigma.fst := (k.mor Γ ι).2.1
theorem v481252 (Γ : w632472) (ι : Γ.α → Type) [∀ a, w707904 (ι a)] : v838904 Γ (Γ.w427383 ι) Sigma.fst := (k.mor Γ ι).2.2.1
theorem v665522 (Γ : w632472) : v838904 Γ (U Γ) Sigma.fst := k.v481252 Γ _
theorem w398810 (Γ : w632472) (ι : Γ.α → Type) [∀ a, w707904 (ι a)] : w063846 (Γ.w899098 ι) fun z => z.2 := (k.mor Γ ι).2.2.2.1
theorem w356495 (Γ : w632472) (ι : Γ.α → Type) [∀ a, w707904 (ι a)] : w295602 (Γ.w427383 ι) fun z => z.2 := (k.mor Γ ι).2.2.2.2.1
theorem w871141 (h : v838904 Γ Δ σ) {τ : Θ.α → Δ.α} (h' : v838904 Δ Θ τ) : v838904 Γ Θ fun c => σ (τ c) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).1 Θ τ h'
theorem v182749 (ι : Γ.α → Type) [∀ a, w707904 (ι a)] (h : v838904 Γ Δ σ) {v : ∀ b, ι (σ b)} (w573381 : w063846 Δ v) : v838904 (Γ.w899098 ι) Δ fun b => ⟨σ b, v b⟩ :=
  ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.1 v w573381
theorem w222759 (ι : Γ.α → Type) [∀ a, w707904 (ι a)] (h : v838904 Γ Δ σ) : v838904 (Γ.w427383 ι) (Δ.w427383 fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩ :=
  ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.1
theorem w590779 (h : v838904 Γ Δ σ) (hP : w418122 Γ P) : w418122 Δ fun b => P (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.1 P hP
theorem v401834 (h : v838904 Γ Δ σ) (hF : w193074 Γ F) : w193074 Δ fun b => F (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.2.1 F hF
theorem v685860 (h : v838904 Γ Δ σ) (t : w568236 Γ ι) : w568236 Δ fun b => ι (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.1 t
theorem v409239 (h : v838904 Γ Δ σ) {v : ∀ a, ι a} (w573381 : w063846 Γ v) : w063846 Δ fun b => v (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.1 v w573381
theorem w355409 (h : v838904 Γ Δ σ) (μ : Δ.α → Type) [∀ a, w707904 (μ a)] : v838904 Γ (Δ.w899098 μ) fun z => σ z.1 := (k.w871141 h (k.w382937 Δ μ) :)
theorem w454046 (h : v838904 Γ Δ σ) (μ : Δ.α → Type) [∀ a, w707904 (μ a)] : v838904 Γ (Δ.w427383 μ) fun z => σ z.1 := (k.w871141 h (k.v481252 Δ μ) :)
theorem w156992 {X : (Γ.w899098 ι).α → ℂ} (hx : w193074 (Γ.w899098 ι) X) (h : v838904 Γ Δ σ) {v : ∀ b, ι (σ b)} (w573381 : w063846 Δ v) : w193074 Δ fun b => X ⟨σ b, v b⟩ :=
  (k.v401834 (k.v182749 ι h w573381) hx :)
theorem w951490 {X : (Γ.w899098 ι).α → ℂ} (hx : w193074 (Γ.w899098 ι) X) (h : v838904 Γ Δ σ) : w193074 (Δ.w899098 fun b => ι (σ b)) fun z => X ⟨σ z.1, z.2⟩ :=
  (k.w156992 hx (k.w355409 h fun b => ι (σ b)) (k.w398810 Δ fun b => ι (σ b)) :)
theorem v560486 (h : w418122 Γ P) : w418122 Γ fun a => ¬ P a := (k.w710044.1 Γ P P h).1
theorem v873474 (h : w418122 Γ P) (h' : w418122 Γ Q) : w418122 Γ fun a => P a ∧ Q a := (k.w710044.1 Γ P Q h).2 h'
theorem v817128 (h : w418122 Γ P) (h' : w418122 Γ Q) : w418122 Γ fun a => P a → Q a := v694194 (k.v560486 (k.v873474 h (k.v560486 h'))) fun _ => by tauto
theorem w780968 {R : Γ.α → Prop} (h : w418122 Γ P) (h' : w418122 Γ Q) (h'' : w418122 Γ R) : w418122 Γ fun a => (P a → Q a) ∧ (¬ P a → R a) :=
  (k.v873474 (k.v817128 h h') (k.v817128 (k.v560486 h) h'') :)
theorem v780494 (h : w682678 Γ P) : w418122 Γ P := k.w710044.2.1 Γ P h
theorem w753228 (Γ : w632472) : w568236 Γ fun _ => Unit := (k.w698839 Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem w589363 {n : Γ.α → ℕ} (hn : w417231 Γ n) : w568236 Γ fun a => Fin (n a) := (k.w698839 Γ (fun _ => Unit) (fun _ => Unit) n).2.1 hn
theorem w504903 (t : w568236 Γ ι) (t' : w568236 Γ κ) : w568236 Γ fun a => ι a × κ a := (((k.w698839 Γ ι κ fun _ => 0).2.2.1 t).2.2 t').1
theorem v908891 {v : ∀ a, ι a} {w : ∀ a, κ a} (w573381 : w063846 Γ v) (hw : w063846 Γ w) : w063846 Γ fun a => (v a, w a) :=
  ((k.w698839 Γ ι κ fun _ => 0).2.2.2.2.1 fun a => (v a, w a)).2 ⟨w573381, hw⟩
theorem w794109 {v : ∀ a, ι a × κ a} (w573381 : w063846 Γ v) : (w063846 Γ fun a => (v a).1) ∧ w063846 Γ fun a => (v a).2 := ((k.w698839 Γ ι κ fun _ => 0).2.2.2.2.1 v).1 w573381
theorem w265577 {v w : ∀ a, ι a} (w573381 : w063846 Γ v) (hw : w063846 Γ w) : w418122 Γ fun a => v a = w a :=
  k.v780494 (((k.w698839 Γ ι ι fun _ => 0).2.2.2.2.2.2.1 v w573381).2.2.2.1 w hw)
section
variable [∀ a, Fintype (ι a)] (t : w568236 Γ ι)
include t
theorem w405410 {R : (Γ.w899098 ι).α → Prop} (h : w418122 (Γ.w899098 ι) R) : w418122 Γ fun a => ∀ i, R ⟨a, i⟩ := (k.w710044.2.2 Γ ι t).1 (fun a i => R ⟨a, i⟩) h
theorem w248713 {R : (Γ.w427383 ι).α → Prop} (h : w418122 (Γ.w427383 ι) R) : w418122 Γ fun a => ∀ x, R ⟨a, x⟩ := ((k.w710044.2.2 Γ ι t).2 (fun a x => R ⟨a, x⟩) h).1
theorem v121055 {R : (Γ.w427383 ι).α → Prop} (h : w418122 (Γ.w427383 ι) R) {X : (Γ.w899098 ι).α → ℂ} (hx : w193074 (Γ.w899098 ι) X) : w418122 Γ fun a => R ⟨a, fun i => X ⟨a, i⟩⟩ :=
  ((k.w710044.2.2 Γ ι t).2 (fun a x => R ⟨a, x⟩) h).2 (fun a i => X ⟨a, i⟩) hx
end
theorem w451419 {R : (U Γ).α → Prop} (h : w418122 (U Γ) R) (hF : w193074 Γ F) : w418122 Γ fun a => R ⟨a, fun _ => F a⟩ :=
  (k.v121055 (k.w753228 Γ) h (k.v401834 (k.w382937 Γ fun _ => Unit) hF) :)
theorem v910903 (Γ : w632472) : w193074 (U Γ) fun z => z.2 () :=
  (k.w156992 (k.w356495 Γ fun _ => Unit) (k.mid (U Γ)) (v597811 (Γ := U Γ) (ι := fun _ => Unit) (fun _ => ()) fun _ => rfl) :)
theorem w788783 (h : w193074 Γ F) : w193074 (U Γ) fun z => F z.1 := (k.v401834 (k.v665522 Γ) h :)
theorem eq (hF : w193074 Γ F) (hG : w193074 Γ G) : w418122 Γ fun a => F a = G a := (k.w451419 (R := fun z => z.2 () = G z.1) hG hF :)
theorem w819471 [∀ a, Fintype (ι a)] (t : w568236 Γ ι) {E : (Γ.w427383 ι).α → ℂ} (hE : w193074 (Γ.w427383 ι) E) {X : (Γ.w899098 ι).α → ℂ} (hx : w193074 (Γ.w899098 ι) X) :
    w193074 Γ fun a => E ⟨a, fun i => X ⟨a, i⟩⟩ :=
  (k.v121055 (k.v685860 (k.v665522 Γ) t) (k.eq (k.v401834 (k.v481252 (U Γ) fun z => ι z.1) (k.v910903 Γ)) (k.v401834 (k.w222759 ι (k.v665522 Γ)) hE)) (k.w951490 hx (k.v665522 Γ)) :)
theorem w086876 (κ : Γ.α → Type) [∀ a, w707904 (κ a)] [∀ a, Fintype (ι a)] (t : w568236 Γ ι) {φ : ((Γ.w427383 ι).w899098 fun z => κ z.1).α → ℂ}
    (hφ : w193074 ((Γ.w427383 ι).w899098 fun z => κ z.1) φ) (h : v838904 Γ Δ σ) {Y : (Δ.w899098 fun b => ι (σ b)).α → ℂ} (hY : w193074 (Δ.w899098 fun b => ι (σ b)) Y)
    {i : ∀ b, κ (σ b)} (hi : w063846 Δ i) : w193074 Δ fun b => φ ⟨⟨σ b, fun l => Y ⟨b, l⟩⟩, i b⟩ :=
  (k.w819471 (k.v685860 h t) (k.w156992 hφ (k.w222759 ι h) (k.v409239 (k.v481252 Δ fun b => ι (σ b)) hi)) hY :)
end K
end w419881.w933832
