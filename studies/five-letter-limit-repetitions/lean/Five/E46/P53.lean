import Five.E46.Data

namespace Five.E46
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

private theorem pass53_1 : Range w5 w3 1 501 :=
  oneRange _ _ 1 500 (by decide +kernel)

private theorem pass53_501 : Range w5 w3 501 1001 :=
  oneRange _ _ 501 500 (by decide +kernel)

private theorem pass53_1001 : Range w5 w3 1001 1501 :=
  oneRange _ _ 1001 500 (by decide +kernel)

private theorem pass53_1501 : Range w5 w3 1501 2001 :=
  oneRange _ _ 1501 500 (by decide +kernel)

private theorem pass53_2001 : Range w5 w3 2001 2501 :=
  oneRange _ _ 2001 500 (by decide +kernel)

private theorem pass53_2501 : Range w5 w3 2501 3001 :=
  oneRange _ _ 2501 500 (by decide +kernel)

private theorem pass53_3001 : Range w5 w3 3001 3501 :=
  oneRange _ _ 3001 500 (by decide +kernel)

private theorem pass53_3501 : Range w5 w3 3501 4001 :=
  oneRange _ _ 3501 500 (by decide +kernel)

private theorem pass53_4001 : Range w5 w3 4001 4501 :=
  oneRange _ _ 4001 500 (by decide +kernel)

private theorem pass53_4501 : Range w5 w3 4501 5001 :=
  oneRange _ _ 4501 500 (by decide +kernel)

private theorem pass53_5001 : Range w5 w3 5001 5501 :=
  oneRange _ _ 5001 500 (by decide +kernel)

private theorem pass53_5501 : Range w5 w3 5501 6001 :=
  oneRange _ _ 5501 500 (by decide +kernel)

private theorem pass53_6001 : Range w5 w3 6001 6501 :=
  oneRange _ _ 6001 500 (by decide +kernel)

private theorem pass53_6501 : Range w5 w3 6501 7001 :=
  oneRange _ _ 6501 500 (by decide +kernel)

private theorem pass53_7001 : Range w5 w3 7001 7501 :=
  oneRange _ _ 7001 500 (by decide +kernel)

private theorem pass53_7501 : Range w5 w3 7501 8001 :=
  oneRange _ _ 7501 500 (by decide +kernel)

private theorem pass53_8001 : Range w5 w3 8001 8501 :=
  oneRange _ _ 8001 500 (by decide +kernel)

private theorem pass53_8501 : Range w5 w3 8501 9001 :=
  oneRange _ _ 8501 500 (by decide +kernel)

private theorem pass53_9001 : Range w5 w3 9001 9501 :=
  oneRange _ _ 9001 500 (by decide +kernel)

private theorem pass53_9501 : Range w5 w3 9501 10001 :=
  oneRange _ _ 9501 500 (by decide +kernel)

private theorem pass53_10001 : Range w5 w3 10001 10501 :=
  oneRange _ _ 10001 500 (by decide +kernel)

private theorem pass53_10501 : Range w5 w3 10501 11001 :=
  oneRange _ _ 10501 500 (by decide +kernel)

private theorem pass53_11001 : Range w5 w3 11001 11440 :=
  oneRange _ _ 11001 439 (by decide +kernel)

theorem safe53 : Range w5 w3 1 11440 :=
  (merge (merge (merge (merge pass53_1 pass53_501) (merge pass53_1001 (merge pass53_1501 pass53_2001))) (merge (merge pass53_2501 (merge pass53_3001 pass53_3501)) (merge pass53_4001 (merge pass53_4501 pass53_5001)))) (merge (merge (merge pass53_5501 (merge pass53_6001 pass53_6501)) (merge pass53_7001 (merge pass53_7501 pass53_8001))) (merge (merge pass53_8501 (merge pass53_9001 pass53_9501)) (merge pass53_10001 (merge pass53_10501 pass53_11001)))))

end Five.E46
