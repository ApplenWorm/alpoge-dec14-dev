import P.M09621

set_option autoImplicit false
noncomputable section
namespace w419881.w351627
open w419881.w688233 MvPolynomial
variable (K : w032377) {Γ Δ : w632472} {ι κ : Γ.α → Type} [∀ a, w707904 (ι a)] [∀ a, w707904 (κ a)] {P Q : Γ.α → Prop} {F G : Γ.α → ℂ} {n n' : Γ.α → ℕ}
  {x y : ∀ a, ι a → ℂ} {v : ∀ a, ι a} {A B : ∀ a, MvPolynomial (ι a) ℂ}

theorem v694194 (h : w418122 Γ P) (e : ∀ a, Q a ↔ P a) : w418122 Γ Q := (funext fun a => propext (e a) : Q = P) ▸ h
theorem w789581 (h : w193074 Γ F) (e : ∀ a, G a = F a) : w193074 Γ G := (funext e : G = F) ▸ h
theorem w685942 (Γ : w632472) {T : Type} [w707904 T] (c : T) : w063846 Γ (ι := fun _ => T) fun _ => c := ⟨fun _ => w707904.cd c, Primrec.const _, fun _ => rfl⟩
include K
variable (Γ ι) in
theorem v653153 : v838904 Γ (Γ.w899098 ι) Sigma.fst := (K.mor Γ ι).2.1
variable (Γ ι) in
theorem w454046 : v838904 Γ (Γ.w427383 ι) Sigma.fst := (K.mor Γ ι).2.2.1
variable (Γ ι) in
theorem v933449 : w063846 (Γ.w899098 ι) fun z => z.2 := (K.mor Γ ι).2.2.2.1
variable (Γ ι) in
theorem v098781 : w295602 (Γ.w427383 ι) fun z => z.2 := (K.mor Γ ι).2.2.2.2.1
section
variable {σ : Δ.α → Γ.α} (m : v838904 Γ Δ σ)
include m
theorem w871141 {Θ : w632472} {τ : Θ.α → Δ.α} (m' : v838904 Δ Θ τ) : v838904 Γ Θ (σ ∘ τ) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).1 Θ τ m'
theorem w567507 (h : w418122 Γ P) : w418122 Δ fun b => P (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.1 P h
theorem w485854 (h : w193074 Γ F) : w193074 Δ fun b => F (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.2.1 F h
theorem w864074 (h : w568236 Γ ι) : w568236 Δ fun b => ι (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.1 h
theorem w184345 (h : w063846 Γ v) : w063846 Δ fun b => v (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 v h
theorem w462872 (h : w309431 Γ A) : w309431 Δ fun b => A (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.2 A h
theorem w191004 (h : w295602 Γ x) {v : ∀ b, ι (σ b)} (w573381 : w063846 Δ v) : w193074 Δ fun b => x (σ b) (v b) := (w485854 K (((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.1 v w573381) h :)
theorem w119351 (h : w295602 Γ x) : w295602 Δ fun b => x (σ b) := (w191004 K (w871141 K m (v653153 K Δ fun b => ι (σ b))) h (v933449 K Δ fun b => ι (σ b)) :)
theorem pS {S : ∀ a, Set (ι a → ℂ)} (h : v568754 Γ S) : v568754 Δ fun b => S (σ b) := (w567507 K ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.1 h :)
end
theorem w156992 (h : w295602 Γ x) (w573381 : w063846 Γ v) : w193074 Γ fun a => x a (v a) := (w191004 K (K.mor Γ ι).1 h w573381 :)
theorem v713283 (h : w418122 Γ P) : w418122 Γ fun a => ¬ P a := (K.w710044.1 Γ P P h).1
theorem w464246 (h : w418122 Γ P) (h' : w418122 Γ Q) : w418122 Γ fun a => P a ∧ Q a := (K.w710044.1 Γ P Q h).2 h'
theorem v825352 (h : w418122 Γ P) (h' : w418122 Γ Q) : w418122 Γ fun a => P a → Q a := v694194 (v713283 K (w464246 K h (v713283 K h'))) fun _ => by tauto
theorem w179868 (h : w418122 Γ P) (h' : w418122 Γ Q) : w418122 Γ fun a => P a ∨ Q a := v694194 (v825352 K (v713283 K h) h') fun _ => by tauto
theorem w134197 (h : w418122 Γ P) (h' : w418122 Γ Q) : w418122 Γ fun a => P a ↔ Q a := v694194 (w464246 K (v825352 K h h') (v825352 K h' h)) fun _ => iff_def
theorem eq (h : w193074 Γ F) (h' : w193074 Γ G) : w418122 Γ fun a => F a = G a := (K.w780666.1 Γ F G h h').1
theorem ad (h : w193074 Γ F) (h' : w193074 Γ G) : w193074 Γ fun a => F a + G a := (K.w780666.1 Γ F G h h').2.1
theorem v665522 (h : w193074 Γ F) (h' : w193074 Γ G) : w193074 Γ fun a => F a * G a := (K.w780666.1 Γ F G h h').2.2.1
theorem w592866 (h : w193074 Γ F) (h' : w193074 Γ G) : w193074 Γ fun a => F a - G a := (K.w780666.1 Γ F G h h').2.2.2.1
theorem w857491 (h : w193074 Γ F) (h' : w417231 Γ n) : w193074 Γ fun a => F a ^ n a := (K.w780666.1 Γ F F h h).2.2.2.2.1 n h'
theorem v356603 (Γ : w632472) : w193074 Γ fun _ => 0 := w789581 (K.w780666.2.1 Γ _ (w685942 Γ (0 : ℤ))) fun _ => Int.cast_zero.symm
theorem v379739 (Γ : w632472) : w193074 Γ fun _ => 1 := w789581 (K.w780666.2.1 Γ _ (w685942 Γ (1 : ℤ))) fun _ => Int.cast_one.symm
theorem w317951 (h : w417231 Γ n) (h' : w417231 Γ n') : w417231 Γ fun a => n a + n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_add
theorem w588168 (h : w417231 Γ n) (h' : w417231 Γ n') : w417231 Γ fun a => n a - n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_sub
theorem w898308 (h : w417231 Γ n) (h' : w417231 Γ n') : w417231 Γ fun a => n a * n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_mul
theorem w968726 (h : w417231 Γ n) (h' : w417231 Γ n') : w418122 Γ fun a => n a ≤ n' a := K.w710044.2.1 Γ _ ((K.num.1 Γ n n' h h').2.2.2 _ Primrec.nat_le)
theorem w349486 (Γ : w632472) : w568236 Γ fun _ => Unit := (K.w698839 Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem w616670 (h : w417231 Γ n) : w568236 Γ fun a => Fin (n a) := (K.w698839 Γ (fun _ => Unit) (fun _ => Unit) n).2.1 h
theorem v979193 (Γ : w632472) : w568236 Γ fun _ => Fin 2 := w616670 K (w685942 Γ 2)
theorem w917920 (h : w568236 Γ ι) (h' : w568236 Γ κ) : w568236 Γ fun a => ι a × κ a := (((K.w698839 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').1
theorem w237790 {w : ∀ a, κ a} (h : w063846 Γ v) (h' : w063846 Γ w) : w063846 Γ fun a => (v a, w a) := ((K.w698839 Γ ι κ fun _ => 0).2.2.2.2.1 _).2 ⟨h, h'⟩
theorem w506766 {v : ∀ a, Fin (n a)} (h : w063846 Γ v) : w417231 Γ fun a => (v a).1 := ((K.w698839 Γ (fun _ => Unit) (fun _ => Unit) n).2.2.2.1 v).1 h
theorem w544493 {w : ∀ a, ι a} (h : w063846 Γ v) (h' : w063846 Γ w) : w418122 Γ fun a => v a = w a :=
  K.w710044.2.1 Γ _ (((K.w698839 Γ ι ι fun _ => 0).2.2.2.2.2.2.1 v h).2.2.2.1 w h')
theorem v224196 (h : w193074 Γ F) (h' : w193074 Γ G) : w295602 Γ fun a => ![F a, G a] :=
  w789581 ((K.w780666.1 _ _ _ (w485854 K (v653153 K Γ fun _ => Fin 2) h) (w485854 K (v653153 K Γ fun _ => Fin 2) h')).2.2.2.2.2 (fun z => z.2 = 0)
    (w544493 K (v933449 K Γ fun _ => Fin 2) (w685942 _ 0))) (by rintro ⟨a, i⟩; fin_cases i <;> rfl)
theorem w153602 (h : w309431 Γ A) (h' : w309431 Γ B) : w309431 Γ fun a => A a * B a := by
  obtain ⟨⟨N, n, h⟩, t⟩ := h
  obtain ⟨⟨N', n', h'⟩, t'⟩ := h'
  exact ⟨⟨_, w317951 K n n', fun a => (totalDegree_mul _ _).trans (add_le_add (h a) (h' a))⟩, w789581 (v665522 K t t') fun _ => map_mul _ _ _⟩
theorem w987003 (h : w309431 Γ A) (h' : w309431 Γ B) : w309431 Γ fun a => A a - B a := by
  obtain ⟨⟨N, n, h⟩, t⟩ := h
  obtain ⟨⟨N', n', h'⟩, t'⟩ := h'
  exact ⟨⟨_, w317951 K n n', fun a => (totalDegree_sub _ _).trans (max_le ((h a).trans le_self_add) ((h' a).trans le_add_self))⟩,
    w789581 (w592866 K t t') fun _ => map_sub _ _ _⟩
variable [∀ a, Fintype (ι a)] (t : w568236 Γ ι)
include t
theorem w379053 {P : (Σ a, ι a) → Prop} (h : w418122 (Γ.w899098 ι) P) : w418122 Γ fun a => ∀ i, P ⟨a, i⟩ := (K.w710044.2.2 Γ ι t).1 (fun a i => P ⟨a, i⟩) h
theorem w623312 {P : (Σ a, ι a → ℂ) → Prop} (h : w418122 (Γ.w427383 ι) P) : w418122 Γ fun a => ∀ i, P ⟨a, i⟩ := ((K.w710044.2.2 Γ ι t).2 (fun a i => P ⟨a, i⟩) h).1
theorem w758238 {P : (Σ a, ι a) → Prop} (h : w418122 (Γ.w899098 ι) P) : w418122 Γ fun a => ∃ i, P ⟨a, i⟩ := v694194 (v713283 K (w379053 K t (v713283 K h))) fun _ => not_forall_not.symm
theorem w604243 {P : (Σ a, ι a → ℂ) → Prop} (h : w418122 (Γ.w427383 ι) P) : w418122 Γ fun a => ∃ i, P ⟨a, i⟩ := v694194 (v713283 K (w623312 K t (v713283 K h))) fun _ => not_forall_not.symm
theorem v509008 {S : ∀ a, Set (ι a → ℂ)} (h : v568754 Γ S) (h' : w295602 Γ x) : w418122 Γ fun a => x a ∈ S a := ((K.w710044.2.2 Γ ι t).2 (fun a i => i ∈ S a) h).2 x h'
theorem w253926 (h : w295602 Γ x) (h' : w295602 Γ y) : w418122 Γ fun a => x a = y a := v694194 (w379053 K t (eq K h h')) fun _ => funext_iff
theorem w942729 {F : (Σ a, ι a) → ℂ} (h : w193074 (Γ.w899098 ι) F) : w193074 Γ fun a => ∑ i, F ⟨a, i⟩ := (K.w780666.2.2.2 Γ ι t (fun a i => F ⟨a, i⟩) h).1
theorem v780494 {F : (Σ a, ι a) → ℂ} (h : w193074 (Γ.w899098 ι) F) : w193074 Γ fun a => ∏ i, F ⟨a, i⟩ := (K.w780666.2.2.2 Γ ι t (fun a i => F ⟨a, i⟩) h).2.1
theorem w130823 (h : w309431 Γ A) (h' : w295602 Γ x) : w193074 Γ fun a => eval (x a) (A a) := (K.w780666.2.2.2 Γ ι t x h').2.2.2.2.1 (fun a y => eval y (A a)) h.2
theorem w590837 (h : w309431 Γ A) (h' : w063846 Γ v) : w309431 Γ fun a => pderiv (v a) (A a) := ((K.w455305 Γ ι t).2 A h).1 v h'
end w419881.w351627
