import P.M09621
set_option autoImplicit false
noncomputable section
namespace w419881.w515003
open MvPolynomial w419881.w688233
variable {Γ Δ Θ : w632472} {σ : Δ.α → Γ.α} {τ : Θ.α → Δ.α} {P Q : Γ.α → Prop} {ι κ : Γ.α → Type} [∀ a, w707904 (ι a)] [∀ a, w707904 (κ a)] {N : Γ.α → ℕ}
theorem v694194 (h : w418122 Γ P) (e : ∀ a, P a ↔ Q a) : w418122 Γ Q := h.imp fun _ k => ⟨k.1, fun a => (e a).symm.trans (k.2 a)⟩
theorem w220534 (c : ℕ) : w417231 Γ fun _ => c := ⟨fun _ => c, Primrec.const c, fun _ => rfl⟩
theorem w579685 (h : w417231 Γ N) : w417231 Γ fun a => N a + 1 := h.elim fun g k => ⟨fun x => g x + 1, Primrec.succ.comp k.1, fun a => congrArg (· + 1) (k.2 a)⟩
variable (K : w032377)
include K
theorem o153732 (h : w418122 Γ P) : w418122 Γ fun a => ¬ P a := (K.w710044.1 Γ P P h).1
theorem w464246 (h : w418122 Γ P) (h' : w418122 Γ Q) : w418122 Γ fun a => P a ∧ Q a := (K.w710044.1 Γ P Q h).2 h'
theorem v825352 (h : w418122 Γ P) (h' : w418122 Γ Q) : w418122 Γ fun a => P a → Q a := v694194 (o153732 K (w464246 K h (o153732 K h'))) fun _ => by tauto
theorem le {M : Γ.α → ℕ} (h : w417231 Γ N) (h' : w417231 Γ M) : w418122 Γ fun a => N a ≤ M a := K.w710044.2.1 _ _ ((K.num.1 Γ N M h h').2.2.2 _ Primrec.nat_le)
theorem v482476 : w568236 Γ fun _ => Unit := (K.w698839 Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem v688623 (h : w417231 Γ N) : w568236 Γ fun a => Fin (N a + 1) := (K.w698839 Γ (fun _ => Unit) (fun _ => Unit) _).2.1 (w579685 h)
theorem w942729 (h : w568236 Γ ι) (h' : w568236 Γ κ) : w568236 Γ fun a => ι a ⊕ κ a := (((K.w698839 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2
theorem m768693 : v838904 Γ (Γ.w899098 ι) Sigma.fst := (K.mor Γ ι).2.1
theorem v481252 : v838904 Γ (Γ.w427383 ι) Sigma.fst := (K.mor Γ ι).2.2.1
theorem w340883 : w295602 (Γ.w427383 ι) fun z => z.2 := (K.mor Γ ι).2.2.2.2.1
theorem v879687 (m : v838904 Γ Δ σ) (m' : v838904 Δ Θ τ) : v838904 Γ Θ fun c => σ (τ c) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).1 Θ τ m'
theorem w590779 (m : v838904 Γ Δ σ) (h : w418122 Γ P) : w418122 Δ fun b => P (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.1 P h
theorem v401834 (m : v838904 Γ Δ σ) {F : Γ.α → ℂ} (h : w193074 Γ F) : w193074 Δ fun b => F (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.2.1 F h
theorem v685860 (m : v838904 Γ Δ σ) (h : w568236 Γ ι) : w568236 Δ fun b => ι (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.1 h
theorem w408590 (m : v838904 Γ Δ σ) (h : w417231 Γ N) : w417231 Δ fun b => N (σ b) := ((K.mor Γ fun _ => ℕ).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 N h
theorem w978985 (m : v838904 Γ Δ σ) {A : ∀ a, MvPolynomial (ι a) ℂ} (h : w309431 Γ A) : w309431 Δ fun b => A (σ b) :=
  ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.2 A h
theorem w899098 (m : v838904 Γ Δ σ) {v : ∀ b, ι (σ b)} (h : w063846 Δ v) : v838904 (Γ.w899098 ι) Δ fun b => ⟨σ b, v b⟩ := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.1 v h
variable {S T : ∀ a, Set (ι a → ℂ)} {x y : ∀ a, ι a → ℂ}
theorem v512875 (m : v838904 Γ Δ σ) (h : v568754 Γ S) : v568754 Δ fun b => S (σ b) := w590779 K ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.1 h
theorem w427383 (m : v838904 Γ Δ σ) (h : w295602 Γ x) : w295602 Δ fun b => x (σ b) :=
  v401834 K (w899098 K (v879687 K m (m768693 K (ι := fun b => ι (σ b)))) (K.mor Δ fun b => ι (σ b)).2.2.2.1) h
theorem w161593 {p : ∀ a, ι a ⊕ κ a → ℂ} (h : w295602 Γ p) : w295602 Γ fun a => p a ∘ .inl :=
  v401834 K (w899098 K (ι := fun a => ι a ⊕ κ a) (m768693 K (ι := ι))
    ((K.w698839 (Γ.w899098 ι) (fun z => ι z.1) (fun z => κ z.1) fun _ => 0).2.2.2.2.2.2.1 _ (K.mor Γ ι).2.2.2.1).2.1) h
theorem v958399 {p : ∀ a, ι a ⊕ κ a → ℂ} (h : w295602 Γ p) : w295602 Γ fun a => p a ∘ .inr :=
  v401834 K (w899098 K (ι := fun a => ι a ⊕ κ a) (m768693 K (ι := κ))
    ((K.w698839 (Γ.w899098 κ) (fun z => κ z.1) (fun z => ι z.1) fun _ => 0).2.2.2.2.2.2.1 _ (K.mor Γ κ).2.2.2.1).2.2.1) h
theorem w317680 {F : Γ.α → ℂ} (h : w193074 Γ F) : w418122 Γ fun a => F a = 0 :=
  v694194 (K.w780666.1 Γ _ _ h (K.w780666.1 Γ F F h h).2.2.2.1).1 fun _ => by rw [sub_self]
variable [∀ a, Fintype (ι a)] (t : w568236 Γ ι)
include t
theorem v599770 {R : ∀ a, (ι a → ℂ) → Prop} (h : w418122 (Γ.w427383 ι) fun z => R z.1 z.2) : w418122 Γ fun a => ∀ x, R a x := ((K.w710044.2.2 Γ ι t).2 R h).1
theorem ex {R : ∀ a, (ι a → ℂ) → Prop} (h : w418122 (Γ.w427383 ι) fun z => R z.1 z.2) : w418122 Γ fun a => ∃ x, R a x :=
  v694194 (o153732 K (v599770 K t (R := fun a x => ¬ R a x) (o153732 K h))) fun _ => not_forall_not
theorem w470490 (h : v568754 Γ S) (v : w295602 Γ x) : w418122 Γ fun a => x a ∈ S a := ((K.w710044.2.2 Γ ι t).2 (fun a x => x ∈ S a) h).2 x v
theorem w341183 (h : w295602 Γ x) (h' : w295602 Γ y) : w418122 Γ fun a => x a = y a :=
  v694194 ((K.w710044.2.2 Γ ι t).1 (fun a i => x a i = y a i) (K.w780666.1 _ _ _ h h').1) fun _ => funext_iff.symm
theorem nz : v568754 Γ fun a => {x : ι a → ℂ | x ≠ 0} :=
  o153732 K (v694194 ((K.w710044.2.2 (Γ.w427383 ι) _ (v685860 K (v481252 K) t)).1 (fun z i => z.2 i = 0) (w317680 K (w340883 K))) fun _ => funext_iff.symm)
theorem w582664 (h : v568754 Γ S) (h' : v568754 Γ T) : w418122 Γ fun a => S a ⊆ T a := v599770 K t (R := fun a x => x ∈ S a → x ∈ T a) (v825352 K h h')
theorem w302158 (h : v568754 Γ S) (h' : v568754 Γ T) : w418122 Γ fun a => S a = T a := v694194 (w464246 K (w582664 K t h h') (w582664 K t h' h)) fun _ => Set.Subset.antisymm_iff.symm
theorem v602622 {z : ∀ a, κ a → ℂ} (h : w295602 Γ x) (h' : w295602 Γ z) : w295602 Γ fun a => Sum.elim (x a) (z a) := (K.w780666.2.2.2 Γ ι t x h).2.2.2.1 κ z h'
theorem w583643 [∀ a, Fintype (κ a)] (t' : w568236 Γ κ) {φ : ∀ a, (ι a → ℂ) → κ a → ℂ} (h : v568754 Γ S) (v : w295602 (Γ.w427383 ι) fun z => φ z.1 z.2) :
    v568754 Γ fun a => φ a '' S a :=
  ex K (Γ := Γ.w427383 κ) (v685860 K (v481252 K) t) (R := fun z x => x ∈ S z.1 ∧ φ z.1 x = z.2) (w464246 K (v512875 K (v481252 K) h)
    (w341183 K (v685860 K (v879687 K (v481252 K) (v481252 K)) t') (w427383 K ((K.mor Γ ι).2.2.2.2.2 (Γ.w427383 κ) _ (v481252 K)).2.2.1 v) (w427383 K (v481252 K) (w340883 K))))
end w419881.w515003
