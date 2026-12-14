import P.M09621
import P.M77110

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w419881.w076083
open MvPolynomial w419881.w688233 Classical
structure w186441 : Prop where
  mor : w596725
  w710044 : w109268
  w698839 : w512857
  num : w181703
  w780666 : w662175
theorem w602031 {Γ : w632472} {P Q : Γ.α → Prop} (e : ∀ a, P a ↔ Q a) (h : w418122 Γ Q) : w418122 Γ P := let ⟨R, g, q⟩ := h; ⟨R, g, fun a => (e a).trans (q a)⟩
theorem w967662 {Γ : w632472} {F G : Γ.α → ℂ} (e : ∀ a, F a = G a) (h : w193074 Γ G) : w193074 Γ F := (_root_.funext e : F = G) ▸ h
namespace w186441
variable (k : w186441) {Γ Δ : w632472} {ι : Γ.α → Type} [∀ a, w707904 (ι a)] {σ : Δ.α → Γ.α} {N : Γ.α → ℕ}
include k
theorem w899098 (ι : Γ.α → Type) [∀ a, w707904 (ι a)] : v838904 Γ (Γ.w899098 ι) Sigma.fst := (k.mor Γ ι).2.1
theorem w427383 (ι : Γ.α → Type) [∀ a, w707904 (ι a)] : v838904 Γ (Γ.w427383 ι) Sigma.fst := (k.mor Γ ι).2.2.1
theorem v597811 (ι : Γ.α → Type) [∀ a, w707904 (ι a)] : w063846 (Γ.w899098 ι) fun z => z.2 := (k.mor Γ ι).2.2.2.1
theorem v098781 (ι : Γ.α → Type) [∀ a, w707904 (ι a)] : w295602 (Γ.w427383 ι) fun z => z.2 := (k.mor Γ ι).2.2.2.2.1
theorem v749107 (h : v838904 Γ Δ σ) {F : Γ.α → ℂ} (f : w193074 Γ F) : w193074 Δ fun b => F (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.2.1 F f
theorem w978985 (h : v838904 Γ Δ σ) (t : w568236 Γ ι) : w568236 Δ fun b => ι (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.1 t
theorem v592540 (h : v838904 Γ Δ σ) {v : ∀ a, ι a} (d : w063846 Γ v) : w063846 Δ fun b => v (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.1 v d
theorem pp (h : v838904 Γ Δ σ) {P : ∀ a, MvPolynomial (ι a) ℂ} (p : w309431 Γ P) : w309431 Δ fun b => P (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.2 P p
theorem w156992 (h : v838904 Γ Δ σ) {x : ∀ a, ι a → ℂ} (hx : w295602 Γ x) {v : ∀ b, ι (σ b)} (d : w063846 Δ v) : w193074 Δ fun b => x (σ b) (v b) :=
  k.v749107 (((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.1 v d) hx
theorem w165243 (h : v838904 Γ Δ σ) {x : ∀ a, ι a → ℂ} (hx : w295602 Γ x) : w295602 Δ fun b => x (σ b) :=
  k.w156992 (Δ := Δ.w899098 fun b => ι (σ b)) (σ := fun z => σ z.1) (((k.mor Γ ι).2.2.2.2.2 Δ σ h).1 _ _ (k.w899098 _)) hx (k.v597811 _)
theorem v514491 (Γ : w632472) : w193074 (Γ.w427383 fun _ => Unit) fun z => z.2 () :=
  k.w156992 (σ := id) (k.mor _ fun _ => Unit).1 (k.v098781 fun _ : Γ.α => Unit) (v := fun _ => ()) ⟨fun _ => 0, Primrec.const _, fun _ => rfl⟩
theorem w684624 (Γ : w632472) (z : ℤ) : w193074 Γ fun _ => (z : ℂ) := k.w780666.2.1 Γ (fun _ => z) ⟨fun _ => w707904.cd z, Primrec.const _, fun _ => rfl⟩
theorem v130047 (Γ : w632472) : w193074 Γ fun _ => 0 := w967662 (fun _ => Int.cast_zero.symm) (k.w684624 Γ 0)
theorem v452230 (Γ : w632472) : w193074 Γ fun _ => 1 := w967662 (fun _ => Int.cast_one.symm) (k.w684624 Γ 1)
theorem v713283 {P : Γ.α → Prop} (p : w418122 Γ P) : w418122 Γ fun a => ¬ P a := (k.w710044.1 Γ P P p).1
theorem w464246 {P Q : Γ.α → Prop} (p : w418122 Γ P) (q : w418122 Γ Q) : w418122 Γ fun a => P a ∧ Q a := (k.w710044.1 Γ P Q p).2 q
theorem eq {F G : Γ.α → ℂ} (f : w193074 Γ F) (g : w193074 Γ G) : w418122 Γ fun a => F a = G a := (k.w780666.1 Γ F G f g).1
theorem mul {F G : Γ.α → ℂ} (f : w193074 Γ F) (g : w193074 Γ G) : w193074 Γ fun a => F a * G a := (k.w780666.1 Γ F G f g).2.2.1
theorem v947633 {F G : Γ.α → ℂ} {P : Γ.α → Prop} [DecidablePred P] (p : w418122 Γ P) (f : w193074 Γ F) (g : w193074 Γ G) : w193074 Γ fun a => if P a then F a else G a :=
  (k.w780666.1 Γ F G f g).2.2.2.2.2 P p
theorem v426578 {v v' : ∀ a, ι a} (d : w063846 Γ v) (d' : w063846 Γ v') : w418122 Γ fun a => v a = v' a :=
  k.w710044.2.1 Γ _ (((k.w698839 Γ ι ι Γ.enc).2.2.2.2.2.2.1 v d).2.2.2.1 v' d')
theorem w942729 {v : ∀ a, ι a} (d : w063846 Γ v) : w063846 Γ fun a => some (v a) := ((k.w698839 Γ ι ι Γ.enc).2.2.2.2.2.2.1 v d).1
theorem v644959 {w : ∀ a, Fin (N a) → ι a} {i : ∀ a, Fin (N a)} (d : w063846 Γ w) (d' : w063846 Γ i) : w063846 Γ fun a => w a (i a) := (k.w698839 Γ ι ι N).2.2.2.2.2.1 w i d d'
theorem w589363 (n : w417231 Γ N) : w568236 Γ fun a => Fin (N a) := (k.w698839 Γ (fun _ => Unit) (fun _ => Unit) N).2.1 n
theorem w731930 (t : w568236 Γ ι) (n : w417231 Γ N) : w568236 Γ fun a => Fin (N a) → Option (ι a) :=
  ((k.w698839 Γ (fun a => Option (ι a)) ι N).2.2.1 ((k.w698839 Γ ι ι N).2.2.1 t).1).2.1 n
variable [∀ a, Fintype (ι a)] (t : w568236 Γ ι)
include t
theorem v078602 {x : ∀ a, ι a → ℂ} (h : w295602 Γ x) : w193074 Γ fun a => ∑ i, x a i := (k.w780666.2.2.2 Γ ι t x h).1
theorem v227210 {x : ∀ a, ι a → ℂ} (h : w295602 Γ x) : w193074 Γ fun a => ∏ i, x a i := (k.w780666.2.2.2 Γ ι t x h).2.1
theorem w465623 {P : ∀ a, ι a → Prop} (h : w418122 (Γ.w899098 ι) fun z => P z.1 z.2) : w418122 Γ fun a => ∀ i, P a i := (k.w710044.2.2 Γ ι t).1 P h
theorem w691979 {P : ∀ a, (ι a → ℂ) → Prop} (h : w418122 (Γ.w427383 ι) fun z => P z.1 z.2) : w418122 Γ fun a => ∀ x, P a x := ((k.w710044.2.2 Γ ι t).2 P h).1
theorem v269580 {w : ∀ a, Fin (N a) → Option (ι a)} (d : w063846 Γ w) {x : ∀ a, ι a → ℂ} (h : w295602 Γ x) : w295602 Γ fun a j => (w a j).elim 1 (x a) :=
  k.w156992 (k.w899098 fun a => Fin (N a)) (k.w780666.2.2.2 Γ ι t x h).2.2.1 (v := fun z => w z.1 z.2) (k.v644959 (k.v592540 (k.w899098 _) d) (k.v597811 _))
theorem v482476 {P : ∀ a, MvPolynomial (ι a) ℂ} (p : w309431 Γ P) : w418122 Γ fun a => IsUnit (P a) :=
  w602031 (fun a => w626910 (P a)) (k.w691979 t (P := fun a x => ¬ eval x (P a) = 0) (k.v713283 (k.eq p.2 (k.v130047 _))))
variable (n : w417231 Γ N)
include n
theorem v454453 {w : ∀ a, Fin (N a) → Option (ι a)} (d : w063846 Γ w) {x : ∀ a, ι a → ℂ} (h : w295602 Γ x) : w193074 Γ fun a => ∏ j, (w a j).elim 1 (x a) :=
  k.v227210 (k.w589363 n) (k.v269580 t d h)
theorem ev {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : w295602 Γ c) {x : ∀ a, ι a → ℂ} (h : w295602 Γ x) : w193074 Γ fun a => eval (x a) (v657442 (c a)) :=
  w967662 (fun a => w992341 (c a) (x a)) (k.v078602 (k.w731930 t n) (x := fun a w => c a w * ∏ j, (w j).elim 1 (x a))
    (k.mul hc (k.v454453 (k.w978985 (k.w899098 _) t) (k.v592540 (k.w899098 _) n) (k.v597811 _) (k.w165243 (k.w899098 _) h))))
theorem w857491 {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : w295602 Γ c) : w309431 Γ fun a => v657442 (c a) :=
  ⟨⟨N, n, fun a => (w246800 _).2 ⟨c a, rfl⟩⟩, k.ev (k.w978985 (k.w427383 ι) t) (k.v592540 (k.w427383 ι) n) (k.w165243 (k.w427383 ι) hc) (k.v098781 ι)⟩
theorem v560712 {w : ∀ a, Fin (N a) → Option (ι a)} (d : w063846 Γ w) {j : ∀ a, Fin (N a)} (w732350 : w063846 Γ j) {i : ∀ a, ι a} (w845117 : w063846 Γ i) {x : ∀ a, ι a → ℂ} (h : w295602 Γ x) :
    w193074 Γ fun a => ∏ l, if l = j a then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a) :=
  k.v227210 (k.w589363 n) (x := fun a l => if l = j a then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a))
    (k.v947633 (k.v426578 (k.v597811 _) (k.v592540 (k.w899098 _) w732350)) (k.v947633 (k.v426578 (k.v644959 (k.v592540 (k.w899098 _) d) (k.v597811 _)) (k.v592540 (k.w899098 _) (k.w942729 w845117))) (k.v452230 _) (k.v130047 _)) (k.v269580 t d h))
theorem v720774 {w : ∀ a, Fin (N a) → Option (ι a)} (d : w063846 Γ w) {i : ∀ a, ι a} (w845117 : w063846 Γ i) {x : ∀ a, ι a → ℂ} (h : w295602 Γ x) :
    w193074 Γ fun a => ∑ j, ∏ l, if l = j then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a) :=
  k.v078602 (k.w589363 n) (x := fun a j => ∏ l, if l = j then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a))
    (k.v560712 (k.w978985 (k.w899098 _) t) (k.v592540 (k.w899098 _) n) (k.v592540 (k.w899098 _) d) (k.v597811 _) (k.v592540 (k.w899098 _) w845117) (k.w165243 (k.w899098 _) h))
theorem w269440 {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : w295602 Γ c) {i : ∀ a, ι a} (w845117 : w063846 Γ i) {x : ∀ a, ι a → ℂ} (h : w295602 Γ x) :
    w193074 Γ fun a => eval (x a) (pderiv (i a) (v657442 (c a))) :=
  w967662 (fun a => w259704 (c a) (i a) (x a)) (k.v078602 (k.w731930 t n)
    (x := fun a w => c a w * ∑ j, ∏ l, if l = j then (if w l = some (i a) then 1 else 0) else (w l).elim 1 (x a))
    (k.mul hc (k.v720774 (k.w978985 (k.w899098 _) t) (k.v592540 (k.w899098 _) n) (k.v597811 _) (k.v592540 (k.w899098 _) w845117) (k.w165243 (k.w899098 _) h))))
theorem w118672 {M : Γ.α → ℕ} (m : w417231 Γ M) {w : ∀ a, Fin (N a) → Option (ι a)} (d : w063846 Γ w) {w' : ∀ a, Fin (M a) → Option (ι a)} (d' : w063846 Γ w') :
    w418122 Γ fun a => ∀ x : ι a → ℂ, ∏ j, (w a j).elim 1 x = ∏ j, (w' a j).elim 1 x :=
  k.w691979 t (P := fun a x => ∏ j, (w a j).elim 1 x = ∏ j, (w' a j).elim 1 x) (k.eq (k.v454453 (k.w978985 (k.w427383 ι) t) (k.v592540 (k.w427383 ι) n) (k.v592540 (k.w427383 ι) d) (k.v098781 ι))
    (k.v454453 (k.w978985 (k.w427383 ι) t) (k.v592540 (k.w427383 ι) m) (k.v592540 (k.w427383 ι) d') (k.v098781 ι)))
theorem v799816 {M : Γ.α → ℕ} (m : w417231 Γ M) {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : w295602 Γ c) {w : ∀ a, Fin (M a) → Option (ι a)} (d : w063846 Γ w) :
    w193074 Γ fun a => ∑ w', if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w a j).elim 1 x then c a w' else 0 :=
  k.v078602 (k.w731930 t n) (x := fun a w' => if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w a j).elim 1 x then c a w' else 0)
    (k.v947633 (k.w118672 (k.w978985 (k.w899098 _) t) (k.v592540 (k.w899098 _) n) (k.v592540 (k.w899098 _) m) (k.v597811 _) (k.v592540 (k.w899098 _) d)) hc (k.v130047 _))
theorem co {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : w295602 Γ c) {u : Γ.α → ℂ} (hu : w193074 Γ u) : w418122 Γ fun a => ∃ m, (v657442 (c a)).coeff m = u a :=
  have m : w417231 Γ fun a => N a + 1 := (k.num.1 Γ N N n n).1 (fun a _ => a + 1) (Primrec.succ.comp Primrec.fst)
  w602031 (fun a => w342544 (c a) (u a)) (k.v713283 (k.w465623 (k.w731930 t m)
    (P := fun a w => ¬ u a = ∑ w', if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w j).elim 1 x then c a w' else 0)
    (k.v713283 (k.eq (k.v749107 (k.w899098 _) hu) (k.v799816 (k.w978985 (k.w899098 _) t) (k.v592540 (k.w899098 _) n) (k.v592540 (k.w899098 _) m) (k.w165243 (k.w899098 _) hc) (k.v597811 _))))))
theorem rep {P : ∀ a, MvPolynomial (ι a) ℂ} (p : w309431 Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {Φ : ∀ a, MvPolynomial (ι a) ℂ → Prop}
    (h : w418122 (Γ.w427383 fun a => Fin (N a) → Option (ι a)) fun z => Φ z.1 (v657442 z.2)) : w418122 Γ fun a => Φ a (P a) :=
  w602031 (fun a => w048211 (d a) (Φ a)) (k.w691979 (k.w731930 t n) (P := fun a c => ¬ ((∀ x, eval x (P a) = eval x (v657442 c)) ∧ ¬ Φ a (v657442 c))) (k.v713283 (k.w464246
    (k.w691979 (k.w978985 (k.w427383 fun a => Fin (N a) → Option (ι a)) t) (P := fun z x => eval x (P z.1) = eval x (v657442 z.2))
      (k.eq (k.pp (k.w427383 _) p).2 (k.w857491 (k.w978985 (k.w427383 _) t) (k.v592540 (k.w427383 _) n) (k.v098781 _)).2)) (k.v713283 h))))
theorem v236714 {P Q : ∀ a, MvPolynomial (ι a) ℂ} (p : w309431 Γ P) (q : w309431 Γ Q) : w418122 Γ fun a => ∀ c' : (Fin (N a) → Option (ι a)) → ℂ,
    ¬ ((∀ x, eval x (P a) = eval x (Q a) * eval x (v657442 c')) ∧ ¬ IsUnit (Q a) ∧ ¬ IsUnit (v657442 c')) :=
  have t' := k.w978985 (k.w427383 fun a => Fin (N a) → Option (ι a)) t
  have r := k.w857491 t' (k.v592540 (k.w427383 _) n) (k.v098781 fun a => Fin (N a) → Option (ι a))
  k.w691979 (k.w731930 t n) (P := fun a c' => ¬ ((∀ x, eval x (P a) = eval x (Q a) * eval x (v657442 c')) ∧ ¬ IsUnit (Q a) ∧ ¬ IsUnit (v657442 c'))) (k.v713283 (k.w464246
    (k.w691979 t' (P := fun z x => eval x (P z.1) = eval x (Q z.1) * eval x (v657442 z.2)) (k.eq (k.pp (k.w427383 _) p).2 (k.mul (k.pp (k.w427383 _) q).2 r.2)))
    (k.w464246 (k.v713283 (k.v482476 t' (k.pp (k.w427383 _) q))) (k.v713283 (k.v482476 t' r)))))
theorem w107538 {P : ∀ a, MvPolynomial (ι a) ℂ} (p : w309431 Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {i : ∀ a, ι a} (w845117 : w063846 Γ i) {x : ∀ a, ι a → ℂ} (h : w295602 Γ x)
    {u : Γ.α → ℂ} (hu : w193074 Γ u) : w418122 Γ fun a => u a = eval (x a) (pderiv (i a) (P a)) :=
  k.rep t n p d (Φ := fun a R => u a = eval (x a) (pderiv (i a) R))
    (k.eq (k.v749107 (k.w427383 _) hu) (k.w269440 (k.w978985 (k.w427383 _) t) (k.v592540 (k.w427383 _) n) (k.v098781 _) (k.v592540 (k.w427383 _) w845117) (k.w165243 (k.w427383 _) h)))
theorem v111333 {P : ∀ a, MvPolynomial (ι a) ℂ} (p : w309431 Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {u : Γ.α → ℂ} (hu : w193074 Γ u) : w418122 Γ fun a => ∃ m, (P a).coeff m = u a :=
  k.rep t n p d (Φ := fun a R => ∃ m, R.coeff m = u a) (k.co (k.w978985 (k.w427383 _) t) (k.v592540 (k.w427383 _) n) (k.v098781 _) (k.v749107 (k.w427383 _) hu))
end w186441

theorem w455305 (mor : w596725) (w710044 : w109268) (w698839 : w512857) (num : w181703) (w780666 : w662175) : w316072 := by
  intro Γ ι _ _ t
  have k : w186441 := ⟨mor, w710044, w698839, num, w780666⟩
  refine ⟨fun N n => ⟨fun a R => w246800 R, fun c hc => k.w857491 t n hc, fun a T h => w312980 T h⟩, fun P p => ?_⟩
  obtain ⟨N, n, d⟩ := p.1
  have m := k.w427383 (Γ := Γ.w427383 ι) fun _ => Unit
  have m' := k.w427383 (Γ := Γ) fun _ => Unit
  refine ⟨fun i w845117 => ⟨⟨N, n, fun a => (w559978 _ _).trans (d a)⟩, ?_⟩, k.v111333 (k.w978985 m' t) (k.v592540 m' n) (k.pp m' p) (fun z => d z.1) (k.v514491 Γ), ?_⟩
  · exact k.w107538 (k.w978985 m (k.w978985 (k.w427383 ι) t)) (k.v592540 m (k.v592540 (k.w427383 ι) n)) (k.pp m (k.pp (k.w427383 ι) p)) (fun z => d z.1.1) (k.v592540 m (k.v592540 (k.w427383 ι) w845117))
      (k.w165243 m (k.v098781 ι)) (k.v514491 _)
  · exact w602031 (fun a => w557590 (d a)) (k.w464246 (k.v713283 (k.v482476 t p)) (k.w691979 (k.w731930 t n) (P := fun a c => ∀ c' : (Fin (N a) → Option (ι a)) → ℂ,
      ¬ ((∀ x, eval x (P a) = eval x (v657442 c) * eval x (v657442 c')) ∧ ¬ IsUnit (v657442 c) ∧ ¬ IsUnit (v657442 c')))
      (k.v236714 (k.w978985 (k.w427383 _) t) (k.v592540 (k.w427383 _) n) (k.pp (k.w427383 _) p) (k.w857491 (k.w978985 (k.w427383 _) t) (k.v592540 (k.w427383 _) n) (k.v098781 _)))))

end w419881.w076083
