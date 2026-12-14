module
public import P.M12374
public import P.M96912
public import P.M67750

@[expose] public section

namespace w439130.V.w214750
open w439130.V.w618655 w439130.V.w618655.w798481 v126221 v518328 v879065

structure w704523 (G : ℕ → ℕ) : Prop where
  w505422 : w771794 G
  all : w902747 G
  w738248 : w338281 G
  w722752 : w998252 G
  w295771 : w731413 G
  product : v477383.w457236 G fun _ => True
  next : w634614 G
  w381944 : Field.w115746 G
  w863547 : w682428 G
  w003833 : w788424 G
  w683356 : w044721 G
  w650267 : w768123 G
  w616154 : w805659.w210951 G
  lang : w805659.w602274 G (w300917 G)

def w104254 (G : ℕ → ℕ) : Prop := ∀ d, w313156.w719683 d (fun n => G (n + d)) fun n => G (n + d)

structure w914624 (G : ℕ → ℕ) : Prop where
  weak : w704523 G
  w961102 : v349236 G
  adjoin : w767388 G → w855058 (w126701^[2] G) (v258121 G)
  free : w139311 G fun _ => True
  pole : w830295 G
  w719260 : w980052 G
  all : w236774 G
  w738248 : w016661 G
  w722752 : w363823 G
  w290733 : w104254 G
  lang : w805659.w709527 G G
  w810432 : w242247 G
  w252182 : w810085 G
  w601869 : w761419 G
  transfer : w249398 G
  kernel : w325181 G
  relative : w447898 G
  push : w230557 G

def w958404 (g : ℕ) : ℕ := ack 13 (g + 5)

def w888625 : ℕ → ℕ := w126701^[10] fun b => ack (4 * b + 21) (b + 5)

def w968718 : Prop := v878938.w449102 → ∀ G G', Lift G G' → w016661 G → w044721 G →
  w768123 G → w104254 G'
def w211980 : Prop := w767388 w958404 ∧ Computable w958404 ∧ w855058 w958404 w704523
def w313652 : Prop := w767388 w888625 ∧ Computable w888625 ∧ w855058 w888625 w914624

end w439130.V.w214750
